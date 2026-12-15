module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s136: memref<2097152xf32>, %s0: memref<4608xf32>, %s1: memref<64xf32>, %s84: memref<1xi64>, %s87: memref<1xi64>, %s90: memref<1xi64>, %s93: memref<1xi64>, %s96: memref<1xi64>, %s99: memref<1xi64>, %s102: memref<1xi64>, %s105: memref<1xi64>, %s108: memref<1xi64>, %s111: memref<1xi64>, %s114: memref<1xi64>, %s117: memref<1xi64>, %s120: memref<1xi64>, %s123: memref<1xi64>, %s126: memref<1xi64>, %s129: memref<1xi64>, %s132: memref<1xi64>, %s135: memref<1xi64>, %s82: memref<64xf32>, %s83: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<64xf32>, %s142: memref<16777216xf32>, %s4: memref<36864xf32>, %s5: memref<64xf32>, %s85: memref<64xf32>, %s86: memref<64xf32>, %s6: memref<64xf32>, %s7: memref<64xf32>, %s149: memref<4194304xf32>, %s8: memref<73728xf32>, %s9: memref<128xf32>, %s88: memref<128xf32>, %s89: memref<128xf32>, %s10: memref<128xf32>, %s11: memref<128xf32>, %s156: memref<8388608xf32>, %s12: memref<147456xf32>, %s13: memref<128xf32>, %s91: memref<128xf32>, %s92: memref<128xf32>, %s14: memref<128xf32>, %s15: memref<128xf32>, %s163: memref<2097152xf32>, %s16: memref<294912xf32>, %s17: memref<256xf32>, %s94: memref<256xf32>, %s95: memref<256xf32>, %s18: memref<256xf32>, %s19: memref<256xf32>, %ws_conv_nhwc_col_37748736_s28: memref<37748736xf32>, %s20: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s28: memref<589824xf32>, %s21: memref<256xf32>, %s97: memref<256xf32>, %s98: memref<256xf32>, %s22: memref<256xf32>, %s23: memref<256xf32>, %ws_conv_nhwc_col_9437184_s34: memref<9437184xf32>, %s24: memref<1179648xf32>, %ws_conv_nhwc_krsc_1179648_s34: memref<1179648xf32>, %s25: memref<512xf32>, %s100: memref<512xf32>, %s101: memref<512xf32>, %s26: memref<512xf32>, %s27: memref<512xf32>, %ws_conv_nhwc_col_18874368_s39: memref<18874368xf32>, %s28: memref<2359296xf32>, %ws_conv_nhwc_krsc_2359296_s39: memref<2359296xf32>, %s29: memref<512xf32>, %s103: memref<512xf32>, %s104: memref<512xf32>, %s30: memref<512xf32>, %s31: memref<512xf32>, %ws_conv_nhwc_col_4718592_s45: memref<4718592xf32>, %s32: memref<4718592xf32>, %ws_conv_nhwc_krsc_4718592_s45: memref<4718592xf32>, %s33: memref<1024xf32>, %s106: memref<1024xf32>, %s107: memref<1024xf32>, %s34: memref<1024xf32>, %s35: memref<1024xf32>, %ws_conv_nhwc_col_9437184_s50: memref<9437184xf32>, %s36: memref<9437184xf32>, %ws_conv_nhwc_krsc_9437184_s50: memref<9437184xf32>, %s37: memref<1024xf32>, %s109: memref<1024xf32>, %s110: memref<1024xf32>, %s38: memref<1024xf32>, %s39: memref<1024xf32>, %s204: memref<1048576xf32>, %s40: memref<2097152xf32>, %ws_tconv_wt_2097152_s55: memref<2097152xf32>, %s41: memref<512xf32>, %ws_conv_nhwc_col_37748736_s57: memref<37748736xf32>, %s42: memref<4718592xf32>, %ws_conv_nhwc_krsc_4718592_s57: memref<4718592xf32>, %s43: memref<512xf32>, %s112: memref<512xf32>, %s113: memref<512xf32>, %s44: memref<512xf32>, %s45: memref<512xf32>, %ws_conv_nhwc_col_18874368_s62: memref<18874368xf32>, %s46: memref<2359296xf32>, %ws_conv_nhwc_krsc_2359296_s62: memref<2359296xf32>, %s47: memref<512xf32>, %s115: memref<512xf32>, %s116: memref<512xf32>, %s48: memref<512xf32>, %s49: memref<512xf32>, %s218: memref<2097152xf32>, %s50: memref<524288xf32>, %ws_tconv_wt_524288_s67: memref<524288xf32>, %s51: memref<256xf32>, %ws_conv_nhwc_col_75497472_s69: memref<75497472xf32>, %s52: memref<1179648xf32>, %ws_conv_nhwc_krsc_1179648_s69: memref<1179648xf32>, %s53: memref<256xf32>, %s118: memref<256xf32>, %s119: memref<256xf32>, %s54: memref<256xf32>, %s55: memref<256xf32>, %ws_conv_nhwc_col_37748736_s74: memref<37748736xf32>, %s56: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s74: memref<589824xf32>, %s57: memref<256xf32>, %s121: memref<256xf32>, %s122: memref<256xf32>, %s58: memref<256xf32>, %s59: memref<256xf32>, %s232: memref<4194304xf32>, %s60: memref<131072xf32>, %ws_tconv_wt_131072_s79: memref<131072xf32>, %s61: memref<128xf32>, %s234: memref<16777216xf32>, %s62: memref<294912xf32>, %s63: memref<128xf32>, %s124: memref<128xf32>, %s125: memref<128xf32>, %s64: memref<128xf32>, %s65: memref<128xf32>, %s240: memref<8388608xf32>, %s66: memref<147456xf32>, %s67: memref<128xf32>, %s127: memref<128xf32>, %s128: memref<128xf32>, %s68: memref<128xf32>, %s69: memref<128xf32>, %s246: memref<8388608xf32>, %s70: memref<32768xf32>, %ws_tconv_wt_32768_s91: memref<32768xf32>, %s71: memref<64xf32>, %s248: memref<33554432xf32>, %s72: memref<73728xf32>, %s73: memref<64xf32>, %s130: memref<64xf32>, %s131: memref<64xf32>, %s74: memref<64xf32>, %s75: memref<64xf32>, %s254: memref<16777216xf32>, %s76: memref<36864xf32>, %s77: memref<64xf32>, %s133: memref<64xf32>, %s134: memref<64xf32>, %s78: memref<64xf32>, %s79: memref<64xf32>, %s80: memref<256xf32>, %s261: memref<1048576xf32>, %s81: memref<4xf32>) {
    %c512 = arith.constant 512 : index
    %c16777216 = arith.constant 16777216 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c32768 = arith.constant 32768 : index
    %c1024 = arith.constant 1024 : index
    %c8388608 = arith.constant 8388608 : index
    %c128 = arith.constant 128 : index
    %c2048 = arith.constant 2048 : index
    %c4194304 = arith.constant 4194304 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c37748736 = arith.constant 37748736 : index
    %c589824 = arith.constant 589824 : index
    %c2304 = arith.constant 2304 : index
    %c4096 = arith.constant 4096 : index
    %c9437184 = arith.constant 9437184 : index
    %c1179648 = arith.constant 1179648 : index
    %c12288 = arith.constant 12288 : index
    %c768 = arith.constant 768 : index
    %c2097152 = arith.constant 2097152 : index
    %c18874368 = arith.constant 18874368 : index
    %c2359296 = arith.constant 2359296 : index
    %c1536 = arith.constant 1536 : index
    %c4718592 = arith.constant 4718592 : index
    %c6144 = arith.constant 6144 : index
    %c1048576 = arith.constant 1048576 : index
    %c3072 = arith.constant 3072 : index
    %c524288 = arith.constant 524288 : index
    %c8192 = arith.constant 8192 : index
    %c75497472 = arith.constant 75497472 : index
    %c4608 = arith.constant 4608 : index
    %c131072 = arith.constant 131072 : index
    %c33554432 = arith.constant 33554432 : index
    %c262144 = arith.constant 262144 : index
    %c4 = arith.constant 4 : index
    %s137 = memref.alloc() : memref<16777216xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s140 = memref.alloc() : memref<64xf32>
    %s141 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s139 = memref.alloc() : memref<16777216xf32>
    %s143 = memref.alloc() : memref<16777216xf32>
    %ws_bn_16384_a_s7 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s7 = memref.alloc() : memref<16384xf32>
    %s146 = memref.alloc() : memref<64xf32>
    %s147 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s145 = memref.alloc() : memref<16777216xf32>
    %s148 = memref.alloc() : memref<16777216xf32>
    %s151 = memref.alloc() : memref<8388608xf32>
    %ws_bn_32768_a_s13 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s13 = memref.alloc() : memref<32768xf32>
    %s154 = memref.alloc() : memref<128xf32>
    %s155 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s13 = memref.alloc() : memref<128xf32>
    %s153 = memref.alloc() : memref<8388608xf32>
    %s157 = memref.alloc() : memref<8388608xf32>
    %ws_bn_32768_a_s18 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s18 = memref.alloc() : memref<32768xf32>
    %s160 = memref.alloc() : memref<128xf32>
    %s161 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s18 = memref.alloc() : memref<128xf32>
    %s159 = memref.alloc() : memref<8388608xf32>
    %s162 = memref.alloc() : memref<8388608xf32>
    %s165 = memref.alloc() : memref<4194304xf32>
    %ws_bn_65536_a_s24 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s24 = memref.alloc() : memref<65536xf32>
    %s168 = memref.alloc() : memref<256xf32>
    %s169 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s24 = memref.alloc() : memref<256xf32>
    %s167 = memref.alloc() : memref<4194304xf32>
    %s170 = memref.alloc() : memref<4194304xf32>
    %ws_nhwc_s170_v1 = memref.alloc() : memref<4194304xf32>
    %s171 = memref.alloc() : memref<4194304xf32>
    %s174 = memref.alloc() : memref<256xf32>
    %s175 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s29 = memref.alloc() : memref<256xf32>
    %s173 = memref.alloc() : memref<4194304xf32>
    %ws_nchw_s173_v2 = memref.alloc() : memref<4194304xf32>
    %s176 = memref.alloc() : memref<4194304xf32>
    %s177 = memref.alloc() : memref<1048576xf32>
    %ws_nhwc_s177_v3 = memref.alloc() : memref<1048576xf32>
    %ws_conv_nhwc_part_6291456_s34 = memref.alloc() : memref<6291456xf32>
    %s179 = memref.alloc() : memref<2097152xf32>
    %s182 = memref.alloc() : memref<512xf32>
    %s183 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s35 = memref.alloc() : memref<512xf32>
    %s181 = memref.alloc() : memref<2097152xf32>
    %ws_nchw_s181_v4 = memref.alloc() : memref<2097152xf32>
    %s184 = memref.alloc() : memref<2097152xf32>
    %ws_nhwc_s184_v5 = memref.alloc() : memref<2097152xf32>
    %ws_conv_nhwc_part_6291456_s39 = memref.alloc() : memref<6291456xf32>
    %s185 = memref.alloc() : memref<2097152xf32>
    %s188 = memref.alloc() : memref<512xf32>
    %s189 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s40 = memref.alloc() : memref<512xf32>
    %s187 = memref.alloc() : memref<2097152xf32>
    %ws_nchw_s187_v6 = memref.alloc() : memref<2097152xf32>
    %s190 = memref.alloc() : memref<2097152xf32>
    %s191 = memref.alloc() : memref<524288xf32>
    %ws_nhwc_s191_v7 = memref.alloc() : memref<524288xf32>
    %ws_conv_nhwc_part_6291456_s45 = memref.alloc() : memref<6291456xf32>
    %s193 = memref.alloc() : memref<1048576xf32>
    %s196 = memref.alloc() : memref<1024xf32>
    %s197 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s46 = memref.alloc() : memref<1024xf32>
    %s195 = memref.alloc() : memref<1048576xf32>
    %ws_nchw_s195_v8 = memref.alloc() : memref<1048576xf32>
    %s198 = memref.alloc() : memref<1048576xf32>
    %ws_nhwc_s198_v9 = memref.alloc() : memref<1048576xf32>
    %ws_conv_nhwc_part_6291456_s50 = memref.alloc() : memref<6291456xf32>
    %s199 = memref.alloc() : memref<1048576xf32>
    %s202 = memref.alloc() : memref<1024xf32>
    %s203 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s51 = memref.alloc() : memref<1024xf32>
    %s201 = memref.alloc() : memref<1048576xf32>
    %ws_nchw_s201_v10 = memref.alloc() : memref<1048576xf32>
    %ws_tconv_c_2097152_s55 = memref.alloc() : memref<2097152xf32>
    %s205 = memref.alloc() : memref<2097152xf32>
    %s206 = memref.alloc() : memref<4194304xf32>
    %ws_nhwc_s206_v11 = memref.alloc() : memref<4194304xf32>
    %ws_conv_nhwc_part_6291456_s57 = memref.alloc() : memref<6291456xf32>
    %s207 = memref.alloc() : memref<2097152xf32>
    %s210 = memref.alloc() : memref<512xf32>
    %s211 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s58 = memref.alloc() : memref<512xf32>
    %s209 = memref.alloc() : memref<2097152xf32>
    %ws_nchw_s209_v12 = memref.alloc() : memref<2097152xf32>
    %s212 = memref.alloc() : memref<2097152xf32>
    %ws_nhwc_s212_v13 = memref.alloc() : memref<2097152xf32>
    %ws_conv_nhwc_part_6291456_s62 = memref.alloc() : memref<6291456xf32>
    %s213 = memref.alloc() : memref<2097152xf32>
    %s216 = memref.alloc() : memref<512xf32>
    %s217 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s63 = memref.alloc() : memref<512xf32>
    %s215 = memref.alloc() : memref<2097152xf32>
    %ws_nchw_s215_v14 = memref.alloc() : memref<2097152xf32>
    %ws_tconv_c_4194304_s67 = memref.alloc() : memref<4194304xf32>
    %s219 = memref.alloc() : memref<4194304xf32>
    %s220 = memref.alloc() : memref<8388608xf32>
    %ws_nhwc_s220_v15 = memref.alloc() : memref<8388608xf32>
    %s221 = memref.alloc() : memref<4194304xf32>
    %s224 = memref.alloc() : memref<256xf32>
    %s225 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s70 = memref.alloc() : memref<256xf32>
    %s223 = memref.alloc() : memref<4194304xf32>
    %ws_nchw_s223_v16 = memref.alloc() : memref<4194304xf32>
    %s226 = memref.alloc() : memref<4194304xf32>
    %ws_nhwc_s226_v17 = memref.alloc() : memref<4194304xf32>
    %s227 = memref.alloc() : memref<4194304xf32>
    %s230 = memref.alloc() : memref<256xf32>
    %s231 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s75 = memref.alloc() : memref<256xf32>
    %s229 = memref.alloc() : memref<4194304xf32>
    %ws_nchw_s229_v18 = memref.alloc() : memref<4194304xf32>
    %ws_tconv_c_8388608_s79 = memref.alloc() : memref<8388608xf32>
    %s233 = memref.alloc() : memref<8388608xf32>
    %s235 = memref.alloc() : memref<8388608xf32>
    %ws_bn_32768_a_s82 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s82 = memref.alloc() : memref<32768xf32>
    %s238 = memref.alloc() : memref<128xf32>
    %s239 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s82 = memref.alloc() : memref<128xf32>
    %s237 = memref.alloc() : memref<8388608xf32>
    %s241 = memref.alloc() : memref<8388608xf32>
    %ws_bn_32768_a_s87 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s87 = memref.alloc() : memref<32768xf32>
    %s244 = memref.alloc() : memref<128xf32>
    %s245 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s87 = memref.alloc() : memref<128xf32>
    %s243 = memref.alloc() : memref<8388608xf32>
    %ws_tconv_c_16777216_s91 = memref.alloc() : memref<16777216xf32>
    %s247 = memref.alloc() : memref<16777216xf32>
    %s249 = memref.alloc() : memref<16777216xf32>
    %ws_bn_16384_a_s94 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s94 = memref.alloc() : memref<16384xf32>
    %s252 = memref.alloc() : memref<64xf32>
    %s253 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s94 = memref.alloc() : memref<64xf32>
    %s251 = memref.alloc() : memref<16777216xf32>
    %s255 = memref.alloc() : memref<16777216xf32>
    %ws_bn_16384_a_s99 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s99 = memref.alloc() : memref<16384xf32>
    %s258 = memref.alloc() : memref<64xf32>
    %s259 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s99 = memref.alloc() : memref<64xf32>
    %s257 = memref.alloc() : memref<16777216xf32>
    %s260 = memref.alloc() : memref<16777216xf32>
    %ws_conv_col_16777216_s103 = memref.alloc() : memref<16777216xf32>
    %ws_conv_part_1048576_s103 = memref.alloc() : memref<1048576xf32>
    func.call @conv2d(%s136, %s0, %s137, %c512) {kcert.stage = "s0_nchw_conv_0"} : (memref<2097152xf32>, memref<4608xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv_epilogue(%s137, %s1, %c16777216) {kcert.stage = "s0_nchw_conv_1"} : (memref<16777216xf32>, memref<64xf32>, index) -> ()
    func.call @tensor_op(%s84, %s87, %s90, %s93, %s96, %s99, %s102, %s105, %s108, %s111, %s114, %s117, %s120, %s123, %s126, %s129, %s132, %s135, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s137, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s137, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s140, %s141, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s82, %s83, %s140, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s137, %s140, %s141, %s2, %s3, %s139, %c16777216) {kcert.stage = "s3_archived_bn_apply"} : (memref<16777216xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<16777216xf32>, index) -> ()
    func.call @softmax_row(%s139, %s142, %c32768) {kcert.stage = "s4_archived_softmax_row"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv2d_0(%s142, %s4, %s143, %c512) {kcert.stage = "s6_archived_conv_tf32_0"} : (memref<16777216xf32>, memref<36864xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv_epilogue(%s143, %s5, %c16777216) {kcert.stage = "s6_archived_conv_tf32_1"} : (memref<16777216xf32>, memref<64xf32>, index) -> ()
    func.call @bn_partials_shifted(%s143, %ws_bn_16384_a_s7, %ws_bn_16384_b_s7, %c64) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s143, %ws_bn_16384_a_s7, %ws_bn_16384_b_s7, %s146, %s147, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s85, %s86, %s146, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s143, %s146, %s147, %s6, %s7, %s145, %c16777216) {kcert.stage = "s8_archived_bn_apply"} : (memref<16777216xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<16777216xf32>, index) -> ()
    func.call @softmax_row_0(%s145, %s148, %c32768) {kcert.stage = "s9_archived_softmax_row"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @pool(%s148, %s149, %c512) {kcert.stage = "s11_archived_pool"} : (memref<16777216xf32>, memref<4194304xf32>, index) -> ()
    func.call @conv2d_1(%s149, %s8, %s151, %c1024) {kcert.stage = "s12_nchw_conv_0"} : (memref<4194304xf32>, memref<73728xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv_epilogue_0(%s151, %s9, %c8388608) {kcert.stage = "s12_nchw_conv_1"} : (memref<8388608xf32>, memref<128xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s151, %ws_bn_32768_a_s13, %ws_bn_32768_b_s13, %c128) {kcert.stage = "s13_archived_bn_stats_0"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s151, %ws_bn_32768_a_s13, %ws_bn_32768_b_s13, %s154, %s155, %ws_bn_128_var_s13, %c128) {kcert.stage = "s13_archived_bn_stats_1"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_0(%s88, %s89, %s154, %ws_bn_128_var_s13, %c128) {kcert.stage = "s13_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_0(%s151, %s154, %s155, %s10, %s11, %s153, %c8388608) {kcert.stage = "s14_archived_bn_apply"} : (memref<8388608xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<8388608xf32>, index) -> ()
    func.call @softmax_row_1(%s153, %s156, %c32768) {kcert.stage = "s15_archived_softmax_row"} : (memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv2d_2(%s156, %s12, %s157, %c1024) {kcert.stage = "s17_archived_conv_tf32_0"} : (memref<8388608xf32>, memref<147456xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv_epilogue_0(%s157, %s13, %c8388608) {kcert.stage = "s17_archived_conv_tf32_1"} : (memref<8388608xf32>, memref<128xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s157, %ws_bn_32768_a_s18, %ws_bn_32768_b_s18, %c128) {kcert.stage = "s18_archived_bn_stats_0"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s157, %ws_bn_32768_a_s18, %ws_bn_32768_b_s18, %s160, %s161, %ws_bn_128_var_s18, %c128) {kcert.stage = "s18_archived_bn_stats_1"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_0(%s91, %s92, %s160, %ws_bn_128_var_s18, %c128) {kcert.stage = "s18_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_0(%s157, %s160, %s161, %s14, %s15, %s159, %c8388608) {kcert.stage = "s19_archived_bn_apply"} : (memref<8388608xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<8388608xf32>, index) -> ()
    func.call @softmax_row_2(%s159, %s162, %c32768) {kcert.stage = "s20_archived_softmax_row"} : (memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @pool_0(%s162, %s163, %c1024) {kcert.stage = "s22_archived_pool"} : (memref<8388608xf32>, memref<2097152xf32>, index) -> ()
    func.call @conv2d_3(%s163, %s16, %s165, %c2048) {kcert.stage = "s23_nchw_conv_0"} : (memref<2097152xf32>, memref<294912xf32>, memref<4194304xf32>, index) -> ()
    func.call @conv_epilogue_1(%s165, %s17, %c4194304) {kcert.stage = "s23_nchw_conv_1"} : (memref<4194304xf32>, memref<256xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s165, %ws_bn_65536_a_s24, %ws_bn_65536_b_s24, %c256) {kcert.stage = "s24_archived_bn_stats_0"} : (memref<4194304xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s165, %ws_bn_65536_a_s24, %ws_bn_65536_b_s24, %s168, %s169, %ws_bn_256_var_s24, %c256) {kcert.stage = "s24_archived_bn_stats_1"} : (memref<4194304xf32>, memref<65536xf32>, memref<65536xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s94, %s95, %s168, %ws_bn_256_var_s24, %c256) {kcert.stage = "s24_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_1(%s165, %s168, %s169, %s18, %s19, %s167, %c4194304) {kcert.stage = "s25_archived_bn_apply"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<4194304xf32>, index) -> ()
    func.call @softmax_row_3(%s167, %s170, %c32768) {kcert.stage = "s26_archived_softmax_row"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @to_nhwc(%s170, %ws_nhwc_s170_v1, %c16384) {kcert.stage = "s28_nhwc_conv_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @nhwc_im2col(%ws_nhwc_s170_v1, %ws_conv_nhwc_col_37748736_s28, %c37748736) {kcert.stage = "s28_nhwc_conv_1"} : (memref<4194304xf32>, memref<37748736xf32>, index) -> ()
    func.call @conv_krsc(%s20, %ws_conv_nhwc_krsc_589824_s28, %c589824) {kcert.stage = "s28_nhwc_conv_2"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_conv_nhwc_col_37748736_s28, %ws_conv_nhwc_krsc_589824_s28, %s171, %s21, %c16384, %c256, %c2304) {kcert.stage = "s28_nhwc_conv_3"} : (memref<37748736xf32>, memref<589824xf32>, memref<4194304xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @bn_stats(%s171, %s174, %s175, %ws_bn_256_var_s29, %s97, %s98, %c256) {kcert.stage = "s29_nhwc_bn_stats_cta"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_2(%s171, %s174, %s175, %s22, %s23, %s173, %c4194304) {kcert.stage = "s30_nhwc_bn_apply"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<4194304xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s173, %ws_nchw_s173_v2, %c4194304) {kcert.stage = "s31_archived_softmax_row_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @softmax_row_4(%ws_nchw_s173_v2, %s176, %c32768) {kcert.stage = "s31_archived_softmax_row_1"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @pool_1(%s176, %s177, %c2048) {kcert.stage = "s33_archived_pool"} : (memref<4194304xf32>, memref<1048576xf32>, index) -> ()
    func.call @to_nhwc_0(%s177, %ws_nhwc_s177_v3, %c4096) {kcert.stage = "s34_nhwc_conv_0"} : (memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @nhwc_im2col_0(%ws_nhwc_s177_v3, %ws_conv_nhwc_col_9437184_s34, %c9437184) {kcert.stage = "s34_nhwc_conv_1"} : (memref<1048576xf32>, memref<9437184xf32>, index) -> ()
    func.call @conv_krsc_0(%s24, %ws_conv_nhwc_krsc_1179648_s34, %c1179648) {kcert.stage = "s34_nhwc_conv_2"} : (memref<1179648xf32>, memref<1179648xf32>, index) -> ()
    func.call @split_partials(%ws_conv_nhwc_col_9437184_s34, %ws_conv_nhwc_krsc_1179648_s34, %ws_conv_nhwc_part_6291456_s34, %c12288, %c512, %c768) {kcert.stage = "s34_nhwc_conv_3"} : (memref<9437184xf32>, memref<1179648xf32>, memref<6291456xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_6291456_s34, %s25, %s179, %c2097152) {kcert.stage = "s34_nhwc_conv_4"} : (memref<6291456xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @bn_stats_0(%s179, %s182, %s183, %ws_bn_512_var_s35, %s100, %s101, %c512) {kcert.stage = "s35_nhwc_bn_stats_cta"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_3(%s179, %s182, %s183, %s26, %s27, %s181, %c2097152) {kcert.stage = "s36_nhwc_bn_apply"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s181, %ws_nchw_s181_v4, %c2097152) {kcert.stage = "s37_archived_softmax_row_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @softmax_row_5(%ws_nchw_s181_v4, %s184, %c32768) {kcert.stage = "s37_archived_softmax_row_1"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @to_nhwc_1(%s184, %ws_nhwc_s184_v5, %c4096) {kcert.stage = "s39_nhwc_conv_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @nhwc_im2col_1(%ws_nhwc_s184_v5, %ws_conv_nhwc_col_18874368_s39, %c18874368) {kcert.stage = "s39_nhwc_conv_1"} : (memref<2097152xf32>, memref<18874368xf32>, index) -> ()
    func.call @conv_krsc_1(%s28, %ws_conv_nhwc_krsc_2359296_s39, %c2359296) {kcert.stage = "s39_nhwc_conv_2"} : (memref<2359296xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_18874368_s39, %ws_conv_nhwc_krsc_2359296_s39, %ws_conv_nhwc_part_6291456_s39, %c12288, %c512, %c1536) {kcert.stage = "s39_nhwc_conv_3"} : (memref<18874368xf32>, memref<2359296xf32>, memref<6291456xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_6291456_s39, %s29, %s185, %c2097152) {kcert.stage = "s39_nhwc_conv_4"} : (memref<6291456xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @bn_stats_0(%s185, %s188, %s189, %ws_bn_512_var_s40, %s103, %s104, %c512) {kcert.stage = "s40_nhwc_bn_stats_cta"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_3(%s185, %s188, %s189, %s30, %s31, %s187, %c2097152) {kcert.stage = "s41_nhwc_bn_apply"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s187, %ws_nchw_s187_v6, %c2097152) {kcert.stage = "s42_archived_softmax_row_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @softmax_row_6(%ws_nchw_s187_v6, %s190, %c32768) {kcert.stage = "s42_archived_softmax_row_1"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @pool_2(%s190, %s191, %c4096) {kcert.stage = "s44_archived_pool"} : (memref<2097152xf32>, memref<524288xf32>, index) -> ()
    func.call @to_nhwc_2(%s191, %ws_nhwc_s191_v7, %c1024) {kcert.stage = "s45_nhwc_conv_0"} : (memref<524288xf32>, memref<524288xf32>, index) -> ()
    func.call @nhwc_im2col_2(%ws_nhwc_s191_v7, %ws_conv_nhwc_col_4718592_s45, %c4718592) {kcert.stage = "s45_nhwc_conv_1"} : (memref<524288xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_2(%s32, %ws_conv_nhwc_krsc_4718592_s45, %c4718592) {kcert.stage = "s45_nhwc_conv_2"} : (memref<4718592xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_nhwc_col_4718592_s45, %ws_conv_nhwc_krsc_4718592_s45, %ws_conv_nhwc_part_6291456_s45, %c6144, %c1024, %c768) {kcert.stage = "s45_nhwc_conv_3"} : (memref<4718592xf32>, memref<4718592xf32>, memref<6291456xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_6291456_s45, %s33, %s193, %c1048576) {kcert.stage = "s45_nhwc_conv_4"} : (memref<6291456xf32>, memref<1024xf32>, memref<1048576xf32>, index) -> ()
    func.call @bn_stats_1(%s193, %s196, %s197, %ws_bn_1024_var_s46, %s106, %s107, %c1024) {kcert.stage = "s46_nhwc_bn_stats_cta"} : (memref<1048576xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_4(%s193, %s196, %s197, %s34, %s35, %s195, %c1048576) {kcert.stage = "s47_nhwc_bn_apply"} : (memref<1048576xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1048576xf32>, index) -> ()
    func.call @nhwc_to_nchw_1(%s195, %ws_nchw_s195_v8, %c1048576) {kcert.stage = "s48_archived_softmax_row_0"} : (memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @softmax_row_7(%ws_nchw_s195_v8, %s198, %c32768) {kcert.stage = "s48_archived_softmax_row_1"} : (memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @to_nhwc_3(%s198, %ws_nhwc_s198_v9, %c1024) {kcert.stage = "s50_nhwc_conv_0"} : (memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @nhwc_im2col_3(%ws_nhwc_s198_v9, %ws_conv_nhwc_col_9437184_s50, %c9437184) {kcert.stage = "s50_nhwc_conv_1"} : (memref<1048576xf32>, memref<9437184xf32>, index) -> ()
    func.call @conv_krsc_3(%s36, %ws_conv_nhwc_krsc_9437184_s50, %c9437184) {kcert.stage = "s50_nhwc_conv_2"} : (memref<9437184xf32>, memref<9437184xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_nhwc_col_9437184_s50, %ws_conv_nhwc_krsc_9437184_s50, %ws_conv_nhwc_part_6291456_s50, %c6144, %c1024, %c1536) {kcert.stage = "s50_nhwc_conv_3"} : (memref<9437184xf32>, memref<9437184xf32>, memref<6291456xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_6291456_s50, %s37, %s199, %c1048576) {kcert.stage = "s50_nhwc_conv_4"} : (memref<6291456xf32>, memref<1024xf32>, memref<1048576xf32>, index) -> ()
    func.call @bn_stats_1(%s199, %s202, %s203, %ws_bn_1024_var_s51, %s109, %s110, %c1024) {kcert.stage = "s51_nhwc_bn_stats_cta"} : (memref<1048576xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_4(%s199, %s202, %s203, %s38, %s39, %s201, %c1048576) {kcert.stage = "s52_nhwc_bn_apply"} : (memref<1048576xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1048576xf32>, index) -> ()
    func.call @nhwc_to_nchw_1(%s201, %ws_nchw_s201_v10, %c1048576) {kcert.stage = "s53_archived_softmax_row_0"} : (memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @softmax_row_7(%ws_nchw_s201_v10, %s204, %c32768) {kcert.stage = "s53_archived_softmax_row_1"} : (memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @tconv_weight(%s40, %ws_tconv_wt_2097152_s55, %c2097152) {kcert.stage = "s55_archived_tconv_single_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%ws_tconv_wt_2097152_s55, %s204, %ws_tconv_c_2097152_s55, %c16384, %c128, %c1024) {kcert.stage = "s55_archived_tconv_single_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @tconv_gather(%ws_tconv_c_2097152_s55, %s41, %s205, %c2097152) {kcert.stage = "s55_archived_tconv_single_2"} : (memref<2097152xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @cat(%s205, %s190, %s206, %c4194304) {kcert.stage = "s56_archived_cat"} : (memref<2097152xf32>, memref<2097152xf32>, memref<4194304xf32>, index) -> ()
    func.call @to_nhwc_4(%s206, %ws_nhwc_s206_v11, %c4096) {kcert.stage = "s57_nhwc_conv_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @nhwc_im2col_4(%ws_nhwc_s206_v11, %ws_conv_nhwc_col_37748736_s57, %c37748736) {kcert.stage = "s57_nhwc_conv_1"} : (memref<4194304xf32>, memref<37748736xf32>, index) -> ()
    func.call @conv_krsc_4(%s42, %ws_conv_nhwc_krsc_4718592_s57, %c4718592) {kcert.stage = "s57_nhwc_conv_2"} : (memref<4718592xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_nhwc_col_37748736_s57, %ws_conv_nhwc_krsc_4718592_s57, %ws_conv_nhwc_part_6291456_s57, %c12288, %c512, %c3072) {kcert.stage = "s57_nhwc_conv_3"} : (memref<37748736xf32>, memref<4718592xf32>, memref<6291456xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_6291456_s57, %s43, %s207, %c2097152) {kcert.stage = "s57_nhwc_conv_4"} : (memref<6291456xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @bn_stats_0(%s207, %s210, %s211, %ws_bn_512_var_s58, %s112, %s113, %c512) {kcert.stage = "s58_nhwc_bn_stats_cta"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_3(%s207, %s210, %s211, %s44, %s45, %s209, %c2097152) {kcert.stage = "s59_nhwc_bn_apply"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s209, %ws_nchw_s209_v12, %c2097152) {kcert.stage = "s60_archived_softmax_row_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @softmax_row_8(%ws_nchw_s209_v12, %s212, %c32768) {kcert.stage = "s60_archived_softmax_row_1"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @to_nhwc_1(%s212, %ws_nhwc_s212_v13, %c4096) {kcert.stage = "s62_nhwc_conv_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @nhwc_im2col_1(%ws_nhwc_s212_v13, %ws_conv_nhwc_col_18874368_s62, %c18874368) {kcert.stage = "s62_nhwc_conv_1"} : (memref<2097152xf32>, memref<18874368xf32>, index) -> ()
    func.call @conv_krsc_1(%s46, %ws_conv_nhwc_krsc_2359296_s62, %c2359296) {kcert.stage = "s62_nhwc_conv_2"} : (memref<2359296xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_18874368_s62, %ws_conv_nhwc_krsc_2359296_s62, %ws_conv_nhwc_part_6291456_s62, %c12288, %c512, %c1536) {kcert.stage = "s62_nhwc_conv_3"} : (memref<18874368xf32>, memref<2359296xf32>, memref<6291456xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_6291456_s62, %s47, %s213, %c2097152) {kcert.stage = "s62_nhwc_conv_4"} : (memref<6291456xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @bn_stats_0(%s213, %s216, %s217, %ws_bn_512_var_s63, %s115, %s116, %c512) {kcert.stage = "s63_nhwc_bn_stats_cta"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_3(%s213, %s216, %s217, %s48, %s49, %s215, %c2097152) {kcert.stage = "s64_nhwc_bn_apply"} : (memref<2097152xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<2097152xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s215, %ws_nchw_s215_v14, %c2097152) {kcert.stage = "s65_archived_softmax_row_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @softmax_row_9(%ws_nchw_s215_v14, %s218, %c32768) {kcert.stage = "s65_archived_softmax_row_1"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @tconv_weight_0(%s50, %ws_tconv_wt_524288_s67, %c524288) {kcert.stage = "s67_archived_tconv_single_0"} : (memref<524288xf32>, memref<524288xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%ws_tconv_wt_524288_s67, %s218, %ws_tconv_c_4194304_s67, %c8192, %c512, %c512) {kcert.stage = "s67_archived_tconv_single_1"} : (memref<524288xf32>, memref<2097152xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @tconv_gather_0(%ws_tconv_c_4194304_s67, %s51, %s219, %c4194304) {kcert.stage = "s67_archived_tconv_single_2"} : (memref<4194304xf32>, memref<256xf32>, memref<4194304xf32>, index) -> ()
    func.call @cat_0(%s219, %s176, %s220, %c8388608) {kcert.stage = "s68_archived_cat"} : (memref<4194304xf32>, memref<4194304xf32>, memref<8388608xf32>, index) -> ()
    func.call @to_nhwc_5(%s220, %ws_nhwc_s220_v15, %c16384) {kcert.stage = "s69_nhwc_conv_0"} : (memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @nhwc_im2col_5(%ws_nhwc_s220_v15, %ws_conv_nhwc_col_75497472_s69, %c75497472) {kcert.stage = "s69_nhwc_conv_1"} : (memref<8388608xf32>, memref<75497472xf32>, index) -> ()
    func.call @conv_krsc_5(%s52, %ws_conv_nhwc_krsc_1179648_s69, %c1179648) {kcert.stage = "s69_nhwc_conv_2"} : (memref<1179648xf32>, memref<1179648xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%ws_conv_nhwc_col_75497472_s69, %ws_conv_nhwc_krsc_1179648_s69, %s221, %s53, %c16384, %c256, %c4608) {kcert.stage = "s69_nhwc_conv_3"} : (memref<75497472xf32>, memref<1179648xf32>, memref<4194304xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @bn_stats(%s221, %s224, %s225, %ws_bn_256_var_s70, %s118, %s119, %c256) {kcert.stage = "s70_nhwc_bn_stats_cta"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_2(%s221, %s224, %s225, %s54, %s55, %s223, %c4194304) {kcert.stage = "s71_nhwc_bn_apply"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<4194304xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s223, %ws_nchw_s223_v16, %c4194304) {kcert.stage = "s72_archived_softmax_row_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @softmax_row_3(%ws_nchw_s223_v16, %s226, %c32768) {kcert.stage = "s72_archived_softmax_row_1"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @to_nhwc(%s226, %ws_nhwc_s226_v17, %c16384) {kcert.stage = "s74_nhwc_conv_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @nhwc_im2col(%ws_nhwc_s226_v17, %ws_conv_nhwc_col_37748736_s74, %c37748736) {kcert.stage = "s74_nhwc_conv_1"} : (memref<4194304xf32>, memref<37748736xf32>, index) -> ()
    func.call @conv_krsc(%s56, %ws_conv_nhwc_krsc_589824_s74, %c589824) {kcert.stage = "s74_nhwc_conv_2"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_conv_nhwc_col_37748736_s74, %ws_conv_nhwc_krsc_589824_s74, %s227, %s57, %c16384, %c256, %c2304) {kcert.stage = "s74_nhwc_conv_3"} : (memref<37748736xf32>, memref<589824xf32>, memref<4194304xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @bn_stats(%s227, %s230, %s231, %ws_bn_256_var_s75, %s121, %s122, %c256) {kcert.stage = "s75_nhwc_bn_stats_cta"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_2(%s227, %s230, %s231, %s58, %s59, %s229, %c4194304) {kcert.stage = "s76_nhwc_bn_apply"} : (memref<4194304xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<4194304xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s229, %ws_nchw_s229_v18, %c4194304) {kcert.stage = "s77_archived_softmax_row_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @softmax_row_3(%ws_nchw_s229_v18, %s232, %c32768) {kcert.stage = "s77_archived_softmax_row_1"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @tconv_weight_1(%s60, %ws_tconv_wt_131072_s79, %c131072) {kcert.stage = "s79_archived_tconv_single_0"} : (memref<131072xf32>, memref<131072xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%ws_tconv_wt_131072_s79, %s232, %ws_tconv_c_8388608_s79, %c4096, %c2048, %c256) {kcert.stage = "s79_archived_tconv_single_1"} : (memref<131072xf32>, memref<4194304xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @tconv_gather_1(%ws_tconv_c_8388608_s79, %s61, %s233, %c8388608) {kcert.stage = "s79_archived_tconv_single_2"} : (memref<8388608xf32>, memref<128xf32>, memref<8388608xf32>, index) -> ()
    func.call @cat_1(%s233, %s162, %s234, %c16777216) {kcert.stage = "s80_archived_cat"} : (memref<8388608xf32>, memref<8388608xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv2d_4(%s234, %s62, %s235, %c1024) {kcert.stage = "s81_archived_conv_tf32_0"} : (memref<16777216xf32>, memref<294912xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv_epilogue_0(%s235, %s63, %c8388608) {kcert.stage = "s81_archived_conv_tf32_1"} : (memref<8388608xf32>, memref<128xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s235, %ws_bn_32768_a_s82, %ws_bn_32768_b_s82, %c128) {kcert.stage = "s82_archived_bn_stats_0"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s235, %ws_bn_32768_a_s82, %ws_bn_32768_b_s82, %s238, %s239, %ws_bn_128_var_s82, %c128) {kcert.stage = "s82_archived_bn_stats_1"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_0(%s124, %s125, %s238, %ws_bn_128_var_s82, %c128) {kcert.stage = "s82_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_0(%s235, %s238, %s239, %s64, %s65, %s237, %c8388608) {kcert.stage = "s83_archived_bn_apply"} : (memref<8388608xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<8388608xf32>, index) -> ()
    func.call @softmax_row_10(%s237, %s240, %c32768) {kcert.stage = "s84_archived_softmax_row"} : (memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv2d_2(%s240, %s66, %s241, %c1024) {kcert.stage = "s86_archived_conv_tf32_0"} : (memref<8388608xf32>, memref<147456xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv_epilogue_0(%s241, %s67, %c8388608) {kcert.stage = "s86_archived_conv_tf32_1"} : (memref<8388608xf32>, memref<128xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s241, %ws_bn_32768_a_s87, %ws_bn_32768_b_s87, %c128) {kcert.stage = "s87_archived_bn_stats_0"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s241, %ws_bn_32768_a_s87, %ws_bn_32768_b_s87, %s244, %s245, %ws_bn_128_var_s87, %c128) {kcert.stage = "s87_archived_bn_stats_1"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_0(%s127, %s128, %s244, %ws_bn_128_var_s87, %c128) {kcert.stage = "s87_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_0(%s241, %s244, %s245, %s68, %s69, %s243, %c8388608) {kcert.stage = "s88_archived_bn_apply"} : (memref<8388608xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<8388608xf32>, index) -> ()
    func.call @softmax_row_10(%s243, %s246, %c32768) {kcert.stage = "s89_archived_softmax_row"} : (memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @tconv_weight_2(%s70, %ws_tconv_wt_32768_s91, %c32768) {kcert.stage = "s91_archived_tconv_single_0"} : (memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%ws_tconv_wt_32768_s91, %s246, %ws_tconv_c_16777216_s91, %c2048, %c8192, %c128) {kcert.stage = "s91_archived_tconv_single_1"} : (memref<32768xf32>, memref<8388608xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @tconv_gather_2(%ws_tconv_c_16777216_s91, %s71, %s247, %c16777216) {kcert.stage = "s91_archived_tconv_single_2"} : (memref<16777216xf32>, memref<64xf32>, memref<16777216xf32>, index) -> ()
    func.call @cat_2(%s247, %s148, %s248, %c33554432) {kcert.stage = "s92_archived_cat"} : (memref<16777216xf32>, memref<16777216xf32>, memref<33554432xf32>, index) -> ()
    func.call @conv2d_5(%s248, %s72, %s249, %c512) {kcert.stage = "s93_archived_conv_tf32_0"} : (memref<33554432xf32>, memref<73728xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv_epilogue(%s249, %s73, %c16777216) {kcert.stage = "s93_archived_conv_tf32_1"} : (memref<16777216xf32>, memref<64xf32>, index) -> ()
    func.call @bn_partials_shifted(%s249, %ws_bn_16384_a_s94, %ws_bn_16384_b_s94, %c64) {kcert.stage = "s94_archived_bn_stats_0"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s249, %ws_bn_16384_a_s94, %ws_bn_16384_b_s94, %s252, %s253, %ws_bn_64_var_s94, %c64) {kcert.stage = "s94_archived_bn_stats_1"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s130, %s131, %s252, %ws_bn_64_var_s94, %c64) {kcert.stage = "s94_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s249, %s252, %s253, %s74, %s75, %s251, %c16777216) {kcert.stage = "s95_archived_bn_apply"} : (memref<16777216xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<16777216xf32>, index) -> ()
    func.call @softmax_row_0(%s251, %s254, %c32768) {kcert.stage = "s96_archived_softmax_row"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv2d_0(%s254, %s76, %s255, %c512) {kcert.stage = "s98_archived_conv_tf32_0"} : (memref<16777216xf32>, memref<36864xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv_epilogue(%s255, %s77, %c16777216) {kcert.stage = "s98_archived_conv_tf32_1"} : (memref<16777216xf32>, memref<64xf32>, index) -> ()
    func.call @bn_partials_shifted(%s255, %ws_bn_16384_a_s99, %ws_bn_16384_b_s99, %c64) {kcert.stage = "s99_archived_bn_stats_0"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s255, %ws_bn_16384_a_s99, %ws_bn_16384_b_s99, %s258, %s259, %ws_bn_64_var_s99, %c64) {kcert.stage = "s99_archived_bn_stats_1"} : (memref<16777216xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s133, %s134, %s258, %ws_bn_64_var_s99, %c64) {kcert.stage = "s99_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s255, %s258, %s259, %s78, %s79, %s257, %c16777216) {kcert.stage = "s100_archived_bn_apply"} : (memref<16777216xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<16777216xf32>, index) -> ()
    func.call @softmax_row_0(%s257, %s260, %c32768) {kcert.stage = "s101_archived_softmax_row"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv_im2col(%s260, %ws_conv_col_16777216_s103, %c16777216) {kcert.stage = "s103_archived_conv_gemm_0"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_16777216_s103, %s80, %ws_conv_part_1048576_s103, %c262144, %c4, %c64) {kcert.stage = "s103_archived_conv_gemm_1"} : (memref<16777216xf32>, memref<256xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_1048576_s103, %s261, %s81, %c1048576) {kcert.stage = "s103_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<1048576xf32>, memref<4xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<2097152xf32>, %weight: memref<4608xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 32768 : index
    %batch_stride = arith.constant 262144 : index
    %out_length = arith.constant 32768 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 512 : index
    %stride_h = arith.constant 512 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 64 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 512 : index
    %extent_w = arith.constant 512 : index
    %shift_w = arith.constant 511 : index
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
          %x = memref.load %input[%address] : memref<2097152xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<16777216xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<16777216xf32>
      %plane = arith.divui %i, %c32768 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %count: index) {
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
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<16777216xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 32768 : index
    %chw = arith.constant 2097152 : index
    %chunk = arith.constant 1024 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 32 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<16777216xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<16777216xf32>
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

  func.func @bn_reduce_shifted(%x: memref<16777216xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 32768 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48800000 : f32
    %fdegrees = arith.constant 0x487FFFC0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<16777216xf32>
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
    %fcount = arith.constant 0x48800000 : f32
    %fdegrees = arith.constant 0x487FFFC0 : f32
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

  func.func @bn_apply(%x: memref<16777216xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 32768 : index
    %channels = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<16777216xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row(%x: memref<16777216xf32>, %y: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 512 : index
    %steps = arith.constant 16 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15, %m16, %m17, %m18, %m19, %m20, %m21, %m22, %m23, %m24, %m25, %m26, %m27, %m28, %m29, %m30, %m31 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity, %a16 = %negative_infinity, %a17 = %negative_infinity, %a18 = %negative_infinity, %a19 = %negative_infinity, %a20 = %negative_infinity, %a21 = %negative_infinity, %a22 = %negative_infinity, %a23 = %negative_infinity, %a24 = %negative_infinity, %a25 = %negative_infinity, %a26 = %negative_infinity, %a27 = %negative_infinity, %a28 = %negative_infinity, %a29 = %negative_infinity, %a30 = %negative_infinity, %a31 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<16777216xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<16777216xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<16777216xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<16777216xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<16777216xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<16777216xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<16777216xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<16777216xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip8_0 = arith.addi %pstep_base, %col8 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<16777216xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip9_0 = arith.addi %pstep_base, %col9 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<16777216xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip10_0 = arith.addi %pstep_base, %col10 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<16777216xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip11_0 = arith.addi %pstep_base, %col11 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<16777216xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip12_0 = arith.addi %pstep_base, %col12 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<16777216xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip13_0 = arith.addi %pstep_base, %col13 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<16777216xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip14_0 = arith.addi %pstep_base, %col14 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<16777216xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip15_0 = arith.addi %pstep_base, %col15 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<16777216xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip16_0 = arith.addi %pstep_base, %col16 : index
          %vp16_0 = memref.load %x[%ip16_0] : memref<16777216xf32>
          %gtp16_0 = arith.cmpf ogt, %vp16_0, %a16 : f32
          %unp16_0 = arith.cmpf uno, %vp16_0, %vp16_0 : f32
          %orp16_0 = arith.select %gtp16_0, %vp16_0, %a16 : f32
          %np16_0 = arith.select %unp16_0, %vp16_0, %orp16_0 : f32
          %ip17_0 = arith.addi %pstep_base, %col17 : index
          %vp17_0 = memref.load %x[%ip17_0] : memref<16777216xf32>
          %gtp17_0 = arith.cmpf ogt, %vp17_0, %a17 : f32
          %unp17_0 = arith.cmpf uno, %vp17_0, %vp17_0 : f32
          %orp17_0 = arith.select %gtp17_0, %vp17_0, %a17 : f32
          %np17_0 = arith.select %unp17_0, %vp17_0, %orp17_0 : f32
          %ip18_0 = arith.addi %pstep_base, %col18 : index
          %vp18_0 = memref.load %x[%ip18_0] : memref<16777216xf32>
          %gtp18_0 = arith.cmpf ogt, %vp18_0, %a18 : f32
          %unp18_0 = arith.cmpf uno, %vp18_0, %vp18_0 : f32
          %orp18_0 = arith.select %gtp18_0, %vp18_0, %a18 : f32
          %np18_0 = arith.select %unp18_0, %vp18_0, %orp18_0 : f32
          %ip19_0 = arith.addi %pstep_base, %col19 : index
          %vp19_0 = memref.load %x[%ip19_0] : memref<16777216xf32>
          %gtp19_0 = arith.cmpf ogt, %vp19_0, %a19 : f32
          %unp19_0 = arith.cmpf uno, %vp19_0, %vp19_0 : f32
          %orp19_0 = arith.select %gtp19_0, %vp19_0, %a19 : f32
          %np19_0 = arith.select %unp19_0, %vp19_0, %orp19_0 : f32
          %ip20_0 = arith.addi %pstep_base, %col20 : index
          %vp20_0 = memref.load %x[%ip20_0] : memref<16777216xf32>
          %gtp20_0 = arith.cmpf ogt, %vp20_0, %a20 : f32
          %unp20_0 = arith.cmpf uno, %vp20_0, %vp20_0 : f32
          %orp20_0 = arith.select %gtp20_0, %vp20_0, %a20 : f32
          %np20_0 = arith.select %unp20_0, %vp20_0, %orp20_0 : f32
          %ip21_0 = arith.addi %pstep_base, %col21 : index
          %vp21_0 = memref.load %x[%ip21_0] : memref<16777216xf32>
          %gtp21_0 = arith.cmpf ogt, %vp21_0, %a21 : f32
          %unp21_0 = arith.cmpf uno, %vp21_0, %vp21_0 : f32
          %orp21_0 = arith.select %gtp21_0, %vp21_0, %a21 : f32
          %np21_0 = arith.select %unp21_0, %vp21_0, %orp21_0 : f32
          %ip22_0 = arith.addi %pstep_base, %col22 : index
          %vp22_0 = memref.load %x[%ip22_0] : memref<16777216xf32>
          %gtp22_0 = arith.cmpf ogt, %vp22_0, %a22 : f32
          %unp22_0 = arith.cmpf uno, %vp22_0, %vp22_0 : f32
          %orp22_0 = arith.select %gtp22_0, %vp22_0, %a22 : f32
          %np22_0 = arith.select %unp22_0, %vp22_0, %orp22_0 : f32
          %ip23_0 = arith.addi %pstep_base, %col23 : index
          %vp23_0 = memref.load %x[%ip23_0] : memref<16777216xf32>
          %gtp23_0 = arith.cmpf ogt, %vp23_0, %a23 : f32
          %unp23_0 = arith.cmpf uno, %vp23_0, %vp23_0 : f32
          %orp23_0 = arith.select %gtp23_0, %vp23_0, %a23 : f32
          %np23_0 = arith.select %unp23_0, %vp23_0, %orp23_0 : f32
          %ip24_0 = arith.addi %pstep_base, %col24 : index
          %vp24_0 = memref.load %x[%ip24_0] : memref<16777216xf32>
          %gtp24_0 = arith.cmpf ogt, %vp24_0, %a24 : f32
          %unp24_0 = arith.cmpf uno, %vp24_0, %vp24_0 : f32
          %orp24_0 = arith.select %gtp24_0, %vp24_0, %a24 : f32
          %np24_0 = arith.select %unp24_0, %vp24_0, %orp24_0 : f32
          %ip25_0 = arith.addi %pstep_base, %col25 : index
          %vp25_0 = memref.load %x[%ip25_0] : memref<16777216xf32>
          %gtp25_0 = arith.cmpf ogt, %vp25_0, %a25 : f32
          %unp25_0 = arith.cmpf uno, %vp25_0, %vp25_0 : f32
          %orp25_0 = arith.select %gtp25_0, %vp25_0, %a25 : f32
          %np25_0 = arith.select %unp25_0, %vp25_0, %orp25_0 : f32
          %ip26_0 = arith.addi %pstep_base, %col26 : index
          %vp26_0 = memref.load %x[%ip26_0] : memref<16777216xf32>
          %gtp26_0 = arith.cmpf ogt, %vp26_0, %a26 : f32
          %unp26_0 = arith.cmpf uno, %vp26_0, %vp26_0 : f32
          %orp26_0 = arith.select %gtp26_0, %vp26_0, %a26 : f32
          %np26_0 = arith.select %unp26_0, %vp26_0, %orp26_0 : f32
          %ip27_0 = arith.addi %pstep_base, %col27 : index
          %vp27_0 = memref.load %x[%ip27_0] : memref<16777216xf32>
          %gtp27_0 = arith.cmpf ogt, %vp27_0, %a27 : f32
          %unp27_0 = arith.cmpf uno, %vp27_0, %vp27_0 : f32
          %orp27_0 = arith.select %gtp27_0, %vp27_0, %a27 : f32
          %np27_0 = arith.select %unp27_0, %vp27_0, %orp27_0 : f32
          %ip28_0 = arith.addi %pstep_base, %col28 : index
          %vp28_0 = memref.load %x[%ip28_0] : memref<16777216xf32>
          %gtp28_0 = arith.cmpf ogt, %vp28_0, %a28 : f32
          %unp28_0 = arith.cmpf uno, %vp28_0, %vp28_0 : f32
          %orp28_0 = arith.select %gtp28_0, %vp28_0, %a28 : f32
          %np28_0 = arith.select %unp28_0, %vp28_0, %orp28_0 : f32
          %ip29_0 = arith.addi %pstep_base, %col29 : index
          %vp29_0 = memref.load %x[%ip29_0] : memref<16777216xf32>
          %gtp29_0 = arith.cmpf ogt, %vp29_0, %a29 : f32
          %unp29_0 = arith.cmpf uno, %vp29_0, %vp29_0 : f32
          %orp29_0 = arith.select %gtp29_0, %vp29_0, %a29 : f32
          %np29_0 = arith.select %unp29_0, %vp29_0, %orp29_0 : f32
          %ip30_0 = arith.addi %pstep_base, %col30 : index
          %vp30_0 = memref.load %x[%ip30_0] : memref<16777216xf32>
          %gtp30_0 = arith.cmpf ogt, %vp30_0, %a30 : f32
          %unp30_0 = arith.cmpf uno, %vp30_0, %vp30_0 : f32
          %orp30_0 = arith.select %gtp30_0, %vp30_0, %a30 : f32
          %np30_0 = arith.select %unp30_0, %vp30_0, %orp30_0 : f32
          %ip31_0 = arith.addi %pstep_base, %col31 : index
          %vp31_0 = memref.load %x[%ip31_0] : memref<16777216xf32>
          %gtp31_0 = arith.cmpf ogt, %vp31_0, %a31 : f32
          %unp31_0 = arith.cmpf uno, %vp31_0, %vp31_0 : f32
          %orp31_0 = arith.select %gtp31_0, %vp31_0, %a31 : f32
          %np31_0 = arith.select %unp31_0, %vp31_0, %orp31_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0, %np8_0, %np9_0, %np10_0, %np11_0, %np12_0, %np13_0, %np14_0, %np15_0, %np16_0, %np17_0, %np18_0, %np19_0, %np20_0, %np21_0, %np22_0, %np23_0, %np24_0, %np25_0, %np26_0, %np27_0, %np28_0, %np29_0, %np30_0, %np31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m16, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m16, %m16 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m16, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m16, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m17, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m17, %m17 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m17, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m17, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m18, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m18, %m18 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m18, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m18, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m19, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m19, %m19 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m19, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m19, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m20, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m20, %m20 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m20, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m20, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m21, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m21, %m21 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m21, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m21, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m22, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m22, %m22 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m22, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m22, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m23, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m23, %m23 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m23, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m23, %ormt0_7 : f32
        %gtmt0_8 = arith.cmpf ogt, %m24, %m8 : f32
        %unmt0_8 = arith.cmpf uno, %m24, %m24 : f32
        %ormt0_8 = arith.select %gtmt0_8, %m24, %m8 : f32
        %mt0_8 = arith.select %unmt0_8, %m24, %ormt0_8 : f32
        %gtmt0_9 = arith.cmpf ogt, %m25, %m9 : f32
        %unmt0_9 = arith.cmpf uno, %m25, %m25 : f32
        %ormt0_9 = arith.select %gtmt0_9, %m25, %m9 : f32
        %mt0_9 = arith.select %unmt0_9, %m25, %ormt0_9 : f32
        %gtmt0_10 = arith.cmpf ogt, %m26, %m10 : f32
        %unmt0_10 = arith.cmpf uno, %m26, %m26 : f32
        %ormt0_10 = arith.select %gtmt0_10, %m26, %m10 : f32
        %mt0_10 = arith.select %unmt0_10, %m26, %ormt0_10 : f32
        %gtmt0_11 = arith.cmpf ogt, %m27, %m11 : f32
        %unmt0_11 = arith.cmpf uno, %m27, %m27 : f32
        %ormt0_11 = arith.select %gtmt0_11, %m27, %m11 : f32
        %mt0_11 = arith.select %unmt0_11, %m27, %ormt0_11 : f32
        %gtmt0_12 = arith.cmpf ogt, %m28, %m12 : f32
        %unmt0_12 = arith.cmpf uno, %m28, %m28 : f32
        %ormt0_12 = arith.select %gtmt0_12, %m28, %m12 : f32
        %mt0_12 = arith.select %unmt0_12, %m28, %ormt0_12 : f32
        %gtmt0_13 = arith.cmpf ogt, %m29, %m13 : f32
        %unmt0_13 = arith.cmpf uno, %m29, %m29 : f32
        %ormt0_13 = arith.select %gtmt0_13, %m29, %m13 : f32
        %mt0_13 = arith.select %unmt0_13, %m29, %ormt0_13 : f32
        %gtmt0_14 = arith.cmpf ogt, %m30, %m14 : f32
        %unmt0_14 = arith.cmpf uno, %m30, %m30 : f32
        %ormt0_14 = arith.select %gtmt0_14, %m30, %m14 : f32
        %mt0_14 = arith.select %unmt0_14, %m30, %ormt0_14 : f32
        %gtmt0_15 = arith.cmpf ogt, %m31, %m15 : f32
        %unmt0_15 = arith.cmpf uno, %m31, %m31 : f32
        %ormt0_15 = arith.select %gtmt0_15, %m31, %m15 : f32
        %mt0_15 = arith.select %unmt0_15, %m31, %ormt0_15 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_8, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_8, %mt0_8 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_8, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_8, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_9, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_9, %mt0_9 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_9, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_9, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_10, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_10, %mt0_10 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_10, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_10, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_11, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_11, %mt0_11 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_11, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_11, %ormt1_3 : f32
        %gtmt1_4 = arith.cmpf ogt, %mt0_12, %mt0_4 : f32
        %unmt1_4 = arith.cmpf uno, %mt0_12, %mt0_12 : f32
        %ormt1_4 = arith.select %gtmt1_4, %mt0_12, %mt0_4 : f32
        %mt1_4 = arith.select %unmt1_4, %mt0_12, %ormt1_4 : f32
        %gtmt1_5 = arith.cmpf ogt, %mt0_13, %mt0_5 : f32
        %unmt1_5 = arith.cmpf uno, %mt0_13, %mt0_13 : f32
        %ormt1_5 = arith.select %gtmt1_5, %mt0_13, %mt0_5 : f32
        %mt1_5 = arith.select %unmt1_5, %mt0_13, %ormt1_5 : f32
        %gtmt1_6 = arith.cmpf ogt, %mt0_14, %mt0_6 : f32
        %unmt1_6 = arith.cmpf uno, %mt0_14, %mt0_14 : f32
        %ormt1_6 = arith.select %gtmt1_6, %mt0_14, %mt0_6 : f32
        %mt1_6 = arith.select %unmt1_6, %mt0_14, %ormt1_6 : f32
        %gtmt1_7 = arith.cmpf ogt, %mt0_15, %mt0_7 : f32
        %unmt1_7 = arith.cmpf uno, %mt0_15, %mt0_15 : f32
        %ormt1_7 = arith.select %gtmt1_7, %mt0_15, %mt0_7 : f32
        %mt1_7 = arith.select %unmt1_7, %mt0_15, %ormt1_7 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_4, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_4, %mt1_4 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_4, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_4, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_5, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_5, %mt1_5 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_5, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_5, %ormt2_1 : f32
        %gtmt2_2 = arith.cmpf ogt, %mt1_6, %mt1_2 : f32
        %unmt2_2 = arith.cmpf uno, %mt1_6, %mt1_6 : f32
        %ormt2_2 = arith.select %gtmt2_2, %mt1_6, %mt1_2 : f32
        %mt2_2 = arith.select %unmt2_2, %mt1_6, %ormt2_2 : f32
        %gtmt2_3 = arith.cmpf ogt, %mt1_7, %mt1_3 : f32
        %unmt2_3 = arith.cmpf uno, %mt1_7, %mt1_7 : f32
        %ormt2_3 = arith.select %gtmt2_3, %mt1_7, %mt1_3 : f32
        %mt2_3 = arith.select %unmt2_3, %mt1_7, %ormt2_3 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_2, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_2, %mt2_2 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_2, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_2, %ormt3_0 : f32
        %gtmt3_1 = arith.cmpf ogt, %mt2_3, %mt2_1 : f32
        %unmt3_1 = arith.cmpf uno, %mt2_3, %mt2_3 : f32
        %ormt3_1 = arith.select %gtmt3_1, %mt2_3, %mt2_1 : f32
        %mt3_1 = arith.select %unmt3_1, %mt2_3, %ormt3_1 : f32
        %gtmt4_0 = arith.cmpf ogt, %mt3_1, %mt3_0 : f32
        %unmt4_0 = arith.cmpf uno, %mt3_1, %mt3_1 : f32
        %ormt4_0 = arith.select %gtmt4_0, %mt3_1, %mt3_0 : f32
        %mt4_0 = arith.select %unmt4_0, %mt3_1, %ormt4_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15, %s16, %s17, %s18, %s19, %s20, %s21, %s22, %s23, %s24, %s25, %s26, %s27, %s28, %s29, %s30, %s31 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero, %b16 = %positive_zero, %b17 = %positive_zero, %b18 = %positive_zero, %b19 = %positive_zero, %b20 = %positive_zero, %b21 = %positive_zero, %b22 = %positive_zero, %b23 = %positive_zero, %b24 = %positive_zero, %b25 = %positive_zero, %b26 = %positive_zero, %b27 = %positive_zero, %b28 = %positive_zero, %b29 = %positive_zero, %b30 = %positive_zero, %b31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<16777216xf32>
          %dq0_0 = arith.subf %vq0_0, %mt4_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<16777216xf32>
          %dq1_0 = arith.subf %vq1_0, %mt4_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<16777216xf32>
          %dq2_0 = arith.subf %vq2_0, %mt4_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<16777216xf32>
          %dq3_0 = arith.subf %vq3_0, %mt4_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<16777216xf32>
          %dq4_0 = arith.subf %vq4_0, %mt4_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<16777216xf32>
          %dq5_0 = arith.subf %vq5_0, %mt4_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<16777216xf32>
          %dq6_0 = arith.subf %vq6_0, %mt4_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<16777216xf32>
          %dq7_0 = arith.subf %vq7_0, %mt4_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq8_0 = arith.addi %qstep_base, %col8 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<16777216xf32>
          %dq8_0 = arith.subf %vq8_0, %mt4_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq9_0 = arith.addi %qstep_base, %col9 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<16777216xf32>
          %dq9_0 = arith.subf %vq9_0, %mt4_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq10_0 = arith.addi %qstep_base, %col10 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<16777216xf32>
          %dq10_0 = arith.subf %vq10_0, %mt4_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq11_0 = arith.addi %qstep_base, %col11 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<16777216xf32>
          %dq11_0 = arith.subf %vq11_0, %mt4_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq12_0 = arith.addi %qstep_base, %col12 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<16777216xf32>
          %dq12_0 = arith.subf %vq12_0, %mt4_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq13_0 = arith.addi %qstep_base, %col13 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<16777216xf32>
          %dq13_0 = arith.subf %vq13_0, %mt4_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq14_0 = arith.addi %qstep_base, %col14 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<16777216xf32>
          %dq14_0 = arith.subf %vq14_0, %mt4_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq15_0 = arith.addi %qstep_base, %col15 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<16777216xf32>
          %dq15_0 = arith.subf %vq15_0, %mt4_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq16_0 = arith.addi %qstep_base, %col16 : index
          %vq16_0 = memref.load %x[%iq16_0] : memref<16777216xf32>
          %dq16_0 = arith.subf %vq16_0, %mt4_0 : f32
          %eq16_0 = math.exp %dq16_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_0 = arith.addf %b16, %eq16_0 : f32
          %iq17_0 = arith.addi %qstep_base, %col17 : index
          %vq17_0 = memref.load %x[%iq17_0] : memref<16777216xf32>
          %dq17_0 = arith.subf %vq17_0, %mt4_0 : f32
          %eq17_0 = math.exp %dq17_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_0 = arith.addf %b17, %eq17_0 : f32
          %iq18_0 = arith.addi %qstep_base, %col18 : index
          %vq18_0 = memref.load %x[%iq18_0] : memref<16777216xf32>
          %dq18_0 = arith.subf %vq18_0, %mt4_0 : f32
          %eq18_0 = math.exp %dq18_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_0 = arith.addf %b18, %eq18_0 : f32
          %iq19_0 = arith.addi %qstep_base, %col19 : index
          %vq19_0 = memref.load %x[%iq19_0] : memref<16777216xf32>
          %dq19_0 = arith.subf %vq19_0, %mt4_0 : f32
          %eq19_0 = math.exp %dq19_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_0 = arith.addf %b19, %eq19_0 : f32
          %iq20_0 = arith.addi %qstep_base, %col20 : index
          %vq20_0 = memref.load %x[%iq20_0] : memref<16777216xf32>
          %dq20_0 = arith.subf %vq20_0, %mt4_0 : f32
          %eq20_0 = math.exp %dq20_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_0 = arith.addf %b20, %eq20_0 : f32
          %iq21_0 = arith.addi %qstep_base, %col21 : index
          %vq21_0 = memref.load %x[%iq21_0] : memref<16777216xf32>
          %dq21_0 = arith.subf %vq21_0, %mt4_0 : f32
          %eq21_0 = math.exp %dq21_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_0 = arith.addf %b21, %eq21_0 : f32
          %iq22_0 = arith.addi %qstep_base, %col22 : index
          %vq22_0 = memref.load %x[%iq22_0] : memref<16777216xf32>
          %dq22_0 = arith.subf %vq22_0, %mt4_0 : f32
          %eq22_0 = math.exp %dq22_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_0 = arith.addf %b22, %eq22_0 : f32
          %iq23_0 = arith.addi %qstep_base, %col23 : index
          %vq23_0 = memref.load %x[%iq23_0] : memref<16777216xf32>
          %dq23_0 = arith.subf %vq23_0, %mt4_0 : f32
          %eq23_0 = math.exp %dq23_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_0 = arith.addf %b23, %eq23_0 : f32
          %iq24_0 = arith.addi %qstep_base, %col24 : index
          %vq24_0 = memref.load %x[%iq24_0] : memref<16777216xf32>
          %dq24_0 = arith.subf %vq24_0, %mt4_0 : f32
          %eq24_0 = math.exp %dq24_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_0 = arith.addf %b24, %eq24_0 : f32
          %iq25_0 = arith.addi %qstep_base, %col25 : index
          %vq25_0 = memref.load %x[%iq25_0] : memref<16777216xf32>
          %dq25_0 = arith.subf %vq25_0, %mt4_0 : f32
          %eq25_0 = math.exp %dq25_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_0 = arith.addf %b25, %eq25_0 : f32
          %iq26_0 = arith.addi %qstep_base, %col26 : index
          %vq26_0 = memref.load %x[%iq26_0] : memref<16777216xf32>
          %dq26_0 = arith.subf %vq26_0, %mt4_0 : f32
          %eq26_0 = math.exp %dq26_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_0 = arith.addf %b26, %eq26_0 : f32
          %iq27_0 = arith.addi %qstep_base, %col27 : index
          %vq27_0 = memref.load %x[%iq27_0] : memref<16777216xf32>
          %dq27_0 = arith.subf %vq27_0, %mt4_0 : f32
          %eq27_0 = math.exp %dq27_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_0 = arith.addf %b27, %eq27_0 : f32
          %iq28_0 = arith.addi %qstep_base, %col28 : index
          %vq28_0 = memref.load %x[%iq28_0] : memref<16777216xf32>
          %dq28_0 = arith.subf %vq28_0, %mt4_0 : f32
          %eq28_0 = math.exp %dq28_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_0 = arith.addf %b28, %eq28_0 : f32
          %iq29_0 = arith.addi %qstep_base, %col29 : index
          %vq29_0 = memref.load %x[%iq29_0] : memref<16777216xf32>
          %dq29_0 = arith.subf %vq29_0, %mt4_0 : f32
          %eq29_0 = math.exp %dq29_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_0 = arith.addf %b29, %eq29_0 : f32
          %iq30_0 = arith.addi %qstep_base, %col30 : index
          %vq30_0 = memref.load %x[%iq30_0] : memref<16777216xf32>
          %dq30_0 = arith.subf %vq30_0, %mt4_0 : f32
          %eq30_0 = math.exp %dq30_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_0 = arith.addf %b30, %eq30_0 : f32
          %iq31_0 = arith.addi %qstep_base, %col31 : index
          %vq31_0 = memref.load %x[%iq31_0] : memref<16777216xf32>
          %dq31_0 = arith.subf %vq31_0, %mt4_0 : f32
          %eq31_0 = math.exp %dq31_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_0 = arith.addf %b31, %eq31_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0, %nq8_0, %nq9_0, %nq10_0, %nq11_0, %nq12_0, %nq13_0, %nq14_0, %nq15_0, %nq16_0, %nq17_0, %nq18_0, %nq19_0, %nq20_0, %nq21_0, %nq22_0, %nq23_0, %nq24_0, %nq25_0, %nq26_0, %nq27_0, %nq28_0, %nq29_0, %nq30_0, %nq31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s16 : f32
        %st0_1 = arith.addf %s1, %s17 : f32
        %st0_2 = arith.addf %s2, %s18 : f32
        %st0_3 = arith.addf %s3, %s19 : f32
        %st0_4 = arith.addf %s4, %s20 : f32
        %st0_5 = arith.addf %s5, %s21 : f32
        %st0_6 = arith.addf %s6, %s22 : f32
        %st0_7 = arith.addf %s7, %s23 : f32
        %st0_8 = arith.addf %s8, %s24 : f32
        %st0_9 = arith.addf %s9, %s25 : f32
        %st0_10 = arith.addf %s10, %s26 : f32
        %st0_11 = arith.addf %s11, %s27 : f32
        %st0_12 = arith.addf %s12, %s28 : f32
        %st0_13 = arith.addf %s13, %s29 : f32
        %st0_14 = arith.addf %s14, %s30 : f32
        %st0_15 = arith.addf %s15, %s31 : f32
        %st1_0 = arith.addf %st0_0, %st0_8 : f32
        %st1_1 = arith.addf %st0_1, %st0_9 : f32
        %st1_2 = arith.addf %st0_2, %st0_10 : f32
        %st1_3 = arith.addf %st0_3, %st0_11 : f32
        %st1_4 = arith.addf %st0_4, %st0_12 : f32
        %st1_5 = arith.addf %st0_5, %st0_13 : f32
        %st1_6 = arith.addf %st0_6, %st0_14 : f32
        %st1_7 = arith.addf %st0_7, %st0_15 : f32
        %st2_0 = arith.addf %st1_0, %st1_4 : f32
        %st2_1 = arith.addf %st1_1, %st1_5 : f32
        %st2_2 = arith.addf %st1_2, %st1_6 : f32
        %st2_3 = arith.addf %st1_3, %st1_7 : f32
        %st3_0 = arith.addf %st2_0, %st2_2 : f32
        %st3_1 = arith.addf %st2_1, %st2_3 : f32
        %st4_0 = arith.addf %st3_0, %st3_1 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<16777216xf32>
        %difference = arith.subf %xv, %mt4_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.divf %numerator, %st4_0 : f32
        memref.store %q, %y[%index] : memref<16777216xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv2d_0(%input: memref<16777216xf32>, %weight: memref<36864xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 32768 : index
    %batch_stride = arith.constant 2097152 : index
    %out_length = arith.constant 32768 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 512 : index
    %stride_h = arith.constant 512 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 64 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 512 : index
    %extent_w = arith.constant 512 : index
    %shift_w = arith.constant 511 : index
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
          %x = memref.load %input[%address] : memref<16777216xf32>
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
        memref.store %sum, %output[%out_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_0(%x: memref<16777216xf32>, %y: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 512 : index
    %steps = arith.constant 16 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15, %m16, %m17, %m18, %m19, %m20, %m21, %m22, %m23, %m24, %m25, %m26, %m27, %m28, %m29, %m30, %m31 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity, %a16 = %negative_infinity, %a17 = %negative_infinity, %a18 = %negative_infinity, %a19 = %negative_infinity, %a20 = %negative_infinity, %a21 = %negative_infinity, %a22 = %negative_infinity, %a23 = %negative_infinity, %a24 = %negative_infinity, %a25 = %negative_infinity, %a26 = %negative_infinity, %a27 = %negative_infinity, %a28 = %negative_infinity, %a29 = %negative_infinity, %a30 = %negative_infinity, %a31 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<16777216xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<16777216xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<16777216xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<16777216xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<16777216xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<16777216xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<16777216xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<16777216xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip8_0 = arith.addi %pstep_base, %col8 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<16777216xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip9_0 = arith.addi %pstep_base, %col9 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<16777216xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip10_0 = arith.addi %pstep_base, %col10 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<16777216xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip11_0 = arith.addi %pstep_base, %col11 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<16777216xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip12_0 = arith.addi %pstep_base, %col12 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<16777216xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip13_0 = arith.addi %pstep_base, %col13 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<16777216xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip14_0 = arith.addi %pstep_base, %col14 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<16777216xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip15_0 = arith.addi %pstep_base, %col15 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<16777216xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip16_0 = arith.addi %pstep_base, %col16 : index
          %vp16_0 = memref.load %x[%ip16_0] : memref<16777216xf32>
          %gtp16_0 = arith.cmpf ogt, %vp16_0, %a16 : f32
          %unp16_0 = arith.cmpf uno, %vp16_0, %vp16_0 : f32
          %orp16_0 = arith.select %gtp16_0, %vp16_0, %a16 : f32
          %np16_0 = arith.select %unp16_0, %vp16_0, %orp16_0 : f32
          %ip17_0 = arith.addi %pstep_base, %col17 : index
          %vp17_0 = memref.load %x[%ip17_0] : memref<16777216xf32>
          %gtp17_0 = arith.cmpf ogt, %vp17_0, %a17 : f32
          %unp17_0 = arith.cmpf uno, %vp17_0, %vp17_0 : f32
          %orp17_0 = arith.select %gtp17_0, %vp17_0, %a17 : f32
          %np17_0 = arith.select %unp17_0, %vp17_0, %orp17_0 : f32
          %ip18_0 = arith.addi %pstep_base, %col18 : index
          %vp18_0 = memref.load %x[%ip18_0] : memref<16777216xf32>
          %gtp18_0 = arith.cmpf ogt, %vp18_0, %a18 : f32
          %unp18_0 = arith.cmpf uno, %vp18_0, %vp18_0 : f32
          %orp18_0 = arith.select %gtp18_0, %vp18_0, %a18 : f32
          %np18_0 = arith.select %unp18_0, %vp18_0, %orp18_0 : f32
          %ip19_0 = arith.addi %pstep_base, %col19 : index
          %vp19_0 = memref.load %x[%ip19_0] : memref<16777216xf32>
          %gtp19_0 = arith.cmpf ogt, %vp19_0, %a19 : f32
          %unp19_0 = arith.cmpf uno, %vp19_0, %vp19_0 : f32
          %orp19_0 = arith.select %gtp19_0, %vp19_0, %a19 : f32
          %np19_0 = arith.select %unp19_0, %vp19_0, %orp19_0 : f32
          %ip20_0 = arith.addi %pstep_base, %col20 : index
          %vp20_0 = memref.load %x[%ip20_0] : memref<16777216xf32>
          %gtp20_0 = arith.cmpf ogt, %vp20_0, %a20 : f32
          %unp20_0 = arith.cmpf uno, %vp20_0, %vp20_0 : f32
          %orp20_0 = arith.select %gtp20_0, %vp20_0, %a20 : f32
          %np20_0 = arith.select %unp20_0, %vp20_0, %orp20_0 : f32
          %ip21_0 = arith.addi %pstep_base, %col21 : index
          %vp21_0 = memref.load %x[%ip21_0] : memref<16777216xf32>
          %gtp21_0 = arith.cmpf ogt, %vp21_0, %a21 : f32
          %unp21_0 = arith.cmpf uno, %vp21_0, %vp21_0 : f32
          %orp21_0 = arith.select %gtp21_0, %vp21_0, %a21 : f32
          %np21_0 = arith.select %unp21_0, %vp21_0, %orp21_0 : f32
          %ip22_0 = arith.addi %pstep_base, %col22 : index
          %vp22_0 = memref.load %x[%ip22_0] : memref<16777216xf32>
          %gtp22_0 = arith.cmpf ogt, %vp22_0, %a22 : f32
          %unp22_0 = arith.cmpf uno, %vp22_0, %vp22_0 : f32
          %orp22_0 = arith.select %gtp22_0, %vp22_0, %a22 : f32
          %np22_0 = arith.select %unp22_0, %vp22_0, %orp22_0 : f32
          %ip23_0 = arith.addi %pstep_base, %col23 : index
          %vp23_0 = memref.load %x[%ip23_0] : memref<16777216xf32>
          %gtp23_0 = arith.cmpf ogt, %vp23_0, %a23 : f32
          %unp23_0 = arith.cmpf uno, %vp23_0, %vp23_0 : f32
          %orp23_0 = arith.select %gtp23_0, %vp23_0, %a23 : f32
          %np23_0 = arith.select %unp23_0, %vp23_0, %orp23_0 : f32
          %ip24_0 = arith.addi %pstep_base, %col24 : index
          %vp24_0 = memref.load %x[%ip24_0] : memref<16777216xf32>
          %gtp24_0 = arith.cmpf ogt, %vp24_0, %a24 : f32
          %unp24_0 = arith.cmpf uno, %vp24_0, %vp24_0 : f32
          %orp24_0 = arith.select %gtp24_0, %vp24_0, %a24 : f32
          %np24_0 = arith.select %unp24_0, %vp24_0, %orp24_0 : f32
          %ip25_0 = arith.addi %pstep_base, %col25 : index
          %vp25_0 = memref.load %x[%ip25_0] : memref<16777216xf32>
          %gtp25_0 = arith.cmpf ogt, %vp25_0, %a25 : f32
          %unp25_0 = arith.cmpf uno, %vp25_0, %vp25_0 : f32
          %orp25_0 = arith.select %gtp25_0, %vp25_0, %a25 : f32
          %np25_0 = arith.select %unp25_0, %vp25_0, %orp25_0 : f32
          %ip26_0 = arith.addi %pstep_base, %col26 : index
          %vp26_0 = memref.load %x[%ip26_0] : memref<16777216xf32>
          %gtp26_0 = arith.cmpf ogt, %vp26_0, %a26 : f32
          %unp26_0 = arith.cmpf uno, %vp26_0, %vp26_0 : f32
          %orp26_0 = arith.select %gtp26_0, %vp26_0, %a26 : f32
          %np26_0 = arith.select %unp26_0, %vp26_0, %orp26_0 : f32
          %ip27_0 = arith.addi %pstep_base, %col27 : index
          %vp27_0 = memref.load %x[%ip27_0] : memref<16777216xf32>
          %gtp27_0 = arith.cmpf ogt, %vp27_0, %a27 : f32
          %unp27_0 = arith.cmpf uno, %vp27_0, %vp27_0 : f32
          %orp27_0 = arith.select %gtp27_0, %vp27_0, %a27 : f32
          %np27_0 = arith.select %unp27_0, %vp27_0, %orp27_0 : f32
          %ip28_0 = arith.addi %pstep_base, %col28 : index
          %vp28_0 = memref.load %x[%ip28_0] : memref<16777216xf32>
          %gtp28_0 = arith.cmpf ogt, %vp28_0, %a28 : f32
          %unp28_0 = arith.cmpf uno, %vp28_0, %vp28_0 : f32
          %orp28_0 = arith.select %gtp28_0, %vp28_0, %a28 : f32
          %np28_0 = arith.select %unp28_0, %vp28_0, %orp28_0 : f32
          %ip29_0 = arith.addi %pstep_base, %col29 : index
          %vp29_0 = memref.load %x[%ip29_0] : memref<16777216xf32>
          %gtp29_0 = arith.cmpf ogt, %vp29_0, %a29 : f32
          %unp29_0 = arith.cmpf uno, %vp29_0, %vp29_0 : f32
          %orp29_0 = arith.select %gtp29_0, %vp29_0, %a29 : f32
          %np29_0 = arith.select %unp29_0, %vp29_0, %orp29_0 : f32
          %ip30_0 = arith.addi %pstep_base, %col30 : index
          %vp30_0 = memref.load %x[%ip30_0] : memref<16777216xf32>
          %gtp30_0 = arith.cmpf ogt, %vp30_0, %a30 : f32
          %unp30_0 = arith.cmpf uno, %vp30_0, %vp30_0 : f32
          %orp30_0 = arith.select %gtp30_0, %vp30_0, %a30 : f32
          %np30_0 = arith.select %unp30_0, %vp30_0, %orp30_0 : f32
          %ip31_0 = arith.addi %pstep_base, %col31 : index
          %vp31_0 = memref.load %x[%ip31_0] : memref<16777216xf32>
          %gtp31_0 = arith.cmpf ogt, %vp31_0, %a31 : f32
          %unp31_0 = arith.cmpf uno, %vp31_0, %vp31_0 : f32
          %orp31_0 = arith.select %gtp31_0, %vp31_0, %a31 : f32
          %np31_0 = arith.select %unp31_0, %vp31_0, %orp31_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0, %np8_0, %np9_0, %np10_0, %np11_0, %np12_0, %np13_0, %np14_0, %np15_0, %np16_0, %np17_0, %np18_0, %np19_0, %np20_0, %np21_0, %np22_0, %np23_0, %np24_0, %np25_0, %np26_0, %np27_0, %np28_0, %np29_0, %np30_0, %np31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m16, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m16, %m16 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m16, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m16, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m17, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m17, %m17 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m17, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m17, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m18, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m18, %m18 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m18, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m18, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m19, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m19, %m19 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m19, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m19, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m20, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m20, %m20 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m20, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m20, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m21, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m21, %m21 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m21, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m21, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m22, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m22, %m22 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m22, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m22, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m23, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m23, %m23 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m23, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m23, %ormt0_7 : f32
        %gtmt0_8 = arith.cmpf ogt, %m24, %m8 : f32
        %unmt0_8 = arith.cmpf uno, %m24, %m24 : f32
        %ormt0_8 = arith.select %gtmt0_8, %m24, %m8 : f32
        %mt0_8 = arith.select %unmt0_8, %m24, %ormt0_8 : f32
        %gtmt0_9 = arith.cmpf ogt, %m25, %m9 : f32
        %unmt0_9 = arith.cmpf uno, %m25, %m25 : f32
        %ormt0_9 = arith.select %gtmt0_9, %m25, %m9 : f32
        %mt0_9 = arith.select %unmt0_9, %m25, %ormt0_9 : f32
        %gtmt0_10 = arith.cmpf ogt, %m26, %m10 : f32
        %unmt0_10 = arith.cmpf uno, %m26, %m26 : f32
        %ormt0_10 = arith.select %gtmt0_10, %m26, %m10 : f32
        %mt0_10 = arith.select %unmt0_10, %m26, %ormt0_10 : f32
        %gtmt0_11 = arith.cmpf ogt, %m27, %m11 : f32
        %unmt0_11 = arith.cmpf uno, %m27, %m27 : f32
        %ormt0_11 = arith.select %gtmt0_11, %m27, %m11 : f32
        %mt0_11 = arith.select %unmt0_11, %m27, %ormt0_11 : f32
        %gtmt0_12 = arith.cmpf ogt, %m28, %m12 : f32
        %unmt0_12 = arith.cmpf uno, %m28, %m28 : f32
        %ormt0_12 = arith.select %gtmt0_12, %m28, %m12 : f32
        %mt0_12 = arith.select %unmt0_12, %m28, %ormt0_12 : f32
        %gtmt0_13 = arith.cmpf ogt, %m29, %m13 : f32
        %unmt0_13 = arith.cmpf uno, %m29, %m29 : f32
        %ormt0_13 = arith.select %gtmt0_13, %m29, %m13 : f32
        %mt0_13 = arith.select %unmt0_13, %m29, %ormt0_13 : f32
        %gtmt0_14 = arith.cmpf ogt, %m30, %m14 : f32
        %unmt0_14 = arith.cmpf uno, %m30, %m30 : f32
        %ormt0_14 = arith.select %gtmt0_14, %m30, %m14 : f32
        %mt0_14 = arith.select %unmt0_14, %m30, %ormt0_14 : f32
        %gtmt0_15 = arith.cmpf ogt, %m31, %m15 : f32
        %unmt0_15 = arith.cmpf uno, %m31, %m31 : f32
        %ormt0_15 = arith.select %gtmt0_15, %m31, %m15 : f32
        %mt0_15 = arith.select %unmt0_15, %m31, %ormt0_15 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_8, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_8, %mt0_8 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_8, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_8, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_9, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_9, %mt0_9 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_9, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_9, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_10, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_10, %mt0_10 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_10, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_10, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_11, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_11, %mt0_11 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_11, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_11, %ormt1_3 : f32
        %gtmt1_4 = arith.cmpf ogt, %mt0_12, %mt0_4 : f32
        %unmt1_4 = arith.cmpf uno, %mt0_12, %mt0_12 : f32
        %ormt1_4 = arith.select %gtmt1_4, %mt0_12, %mt0_4 : f32
        %mt1_4 = arith.select %unmt1_4, %mt0_12, %ormt1_4 : f32
        %gtmt1_5 = arith.cmpf ogt, %mt0_13, %mt0_5 : f32
        %unmt1_5 = arith.cmpf uno, %mt0_13, %mt0_13 : f32
        %ormt1_5 = arith.select %gtmt1_5, %mt0_13, %mt0_5 : f32
        %mt1_5 = arith.select %unmt1_5, %mt0_13, %ormt1_5 : f32
        %gtmt1_6 = arith.cmpf ogt, %mt0_14, %mt0_6 : f32
        %unmt1_6 = arith.cmpf uno, %mt0_14, %mt0_14 : f32
        %ormt1_6 = arith.select %gtmt1_6, %mt0_14, %mt0_6 : f32
        %mt1_6 = arith.select %unmt1_6, %mt0_14, %ormt1_6 : f32
        %gtmt1_7 = arith.cmpf ogt, %mt0_15, %mt0_7 : f32
        %unmt1_7 = arith.cmpf uno, %mt0_15, %mt0_15 : f32
        %ormt1_7 = arith.select %gtmt1_7, %mt0_15, %mt0_7 : f32
        %mt1_7 = arith.select %unmt1_7, %mt0_15, %ormt1_7 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_4, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_4, %mt1_4 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_4, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_4, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_5, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_5, %mt1_5 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_5, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_5, %ormt2_1 : f32
        %gtmt2_2 = arith.cmpf ogt, %mt1_6, %mt1_2 : f32
        %unmt2_2 = arith.cmpf uno, %mt1_6, %mt1_6 : f32
        %ormt2_2 = arith.select %gtmt2_2, %mt1_6, %mt1_2 : f32
        %mt2_2 = arith.select %unmt2_2, %mt1_6, %ormt2_2 : f32
        %gtmt2_3 = arith.cmpf ogt, %mt1_7, %mt1_3 : f32
        %unmt2_3 = arith.cmpf uno, %mt1_7, %mt1_7 : f32
        %ormt2_3 = arith.select %gtmt2_3, %mt1_7, %mt1_3 : f32
        %mt2_3 = arith.select %unmt2_3, %mt1_7, %ormt2_3 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_2, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_2, %mt2_2 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_2, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_2, %ormt3_0 : f32
        %gtmt3_1 = arith.cmpf ogt, %mt2_3, %mt2_1 : f32
        %unmt3_1 = arith.cmpf uno, %mt2_3, %mt2_3 : f32
        %ormt3_1 = arith.select %gtmt3_1, %mt2_3, %mt2_1 : f32
        %mt3_1 = arith.select %unmt3_1, %mt2_3, %ormt3_1 : f32
        %gtmt4_0 = arith.cmpf ogt, %mt3_1, %mt3_0 : f32
        %unmt4_0 = arith.cmpf uno, %mt3_1, %mt3_1 : f32
        %ormt4_0 = arith.select %gtmt4_0, %mt3_1, %mt3_0 : f32
        %mt4_0 = arith.select %unmt4_0, %mt3_1, %ormt4_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15, %s16, %s17, %s18, %s19, %s20, %s21, %s22, %s23, %s24, %s25, %s26, %s27, %s28, %s29, %s30, %s31 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero, %b16 = %positive_zero, %b17 = %positive_zero, %b18 = %positive_zero, %b19 = %positive_zero, %b20 = %positive_zero, %b21 = %positive_zero, %b22 = %positive_zero, %b23 = %positive_zero, %b24 = %positive_zero, %b25 = %positive_zero, %b26 = %positive_zero, %b27 = %positive_zero, %b28 = %positive_zero, %b29 = %positive_zero, %b30 = %positive_zero, %b31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<16777216xf32>
          %dq0_0 = arith.subf %vq0_0, %mt4_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<16777216xf32>
          %dq1_0 = arith.subf %vq1_0, %mt4_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<16777216xf32>
          %dq2_0 = arith.subf %vq2_0, %mt4_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<16777216xf32>
          %dq3_0 = arith.subf %vq3_0, %mt4_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<16777216xf32>
          %dq4_0 = arith.subf %vq4_0, %mt4_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<16777216xf32>
          %dq5_0 = arith.subf %vq5_0, %mt4_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<16777216xf32>
          %dq6_0 = arith.subf %vq6_0, %mt4_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<16777216xf32>
          %dq7_0 = arith.subf %vq7_0, %mt4_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq8_0 = arith.addi %qstep_base, %col8 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<16777216xf32>
          %dq8_0 = arith.subf %vq8_0, %mt4_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq9_0 = arith.addi %qstep_base, %col9 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<16777216xf32>
          %dq9_0 = arith.subf %vq9_0, %mt4_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq10_0 = arith.addi %qstep_base, %col10 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<16777216xf32>
          %dq10_0 = arith.subf %vq10_0, %mt4_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq11_0 = arith.addi %qstep_base, %col11 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<16777216xf32>
          %dq11_0 = arith.subf %vq11_0, %mt4_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq12_0 = arith.addi %qstep_base, %col12 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<16777216xf32>
          %dq12_0 = arith.subf %vq12_0, %mt4_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq13_0 = arith.addi %qstep_base, %col13 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<16777216xf32>
          %dq13_0 = arith.subf %vq13_0, %mt4_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq14_0 = arith.addi %qstep_base, %col14 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<16777216xf32>
          %dq14_0 = arith.subf %vq14_0, %mt4_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq15_0 = arith.addi %qstep_base, %col15 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<16777216xf32>
          %dq15_0 = arith.subf %vq15_0, %mt4_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq16_0 = arith.addi %qstep_base, %col16 : index
          %vq16_0 = memref.load %x[%iq16_0] : memref<16777216xf32>
          %dq16_0 = arith.subf %vq16_0, %mt4_0 : f32
          %eq16_0 = math.exp %dq16_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_0 = arith.addf %b16, %eq16_0 : f32
          %iq17_0 = arith.addi %qstep_base, %col17 : index
          %vq17_0 = memref.load %x[%iq17_0] : memref<16777216xf32>
          %dq17_0 = arith.subf %vq17_0, %mt4_0 : f32
          %eq17_0 = math.exp %dq17_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_0 = arith.addf %b17, %eq17_0 : f32
          %iq18_0 = arith.addi %qstep_base, %col18 : index
          %vq18_0 = memref.load %x[%iq18_0] : memref<16777216xf32>
          %dq18_0 = arith.subf %vq18_0, %mt4_0 : f32
          %eq18_0 = math.exp %dq18_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_0 = arith.addf %b18, %eq18_0 : f32
          %iq19_0 = arith.addi %qstep_base, %col19 : index
          %vq19_0 = memref.load %x[%iq19_0] : memref<16777216xf32>
          %dq19_0 = arith.subf %vq19_0, %mt4_0 : f32
          %eq19_0 = math.exp %dq19_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_0 = arith.addf %b19, %eq19_0 : f32
          %iq20_0 = arith.addi %qstep_base, %col20 : index
          %vq20_0 = memref.load %x[%iq20_0] : memref<16777216xf32>
          %dq20_0 = arith.subf %vq20_0, %mt4_0 : f32
          %eq20_0 = math.exp %dq20_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_0 = arith.addf %b20, %eq20_0 : f32
          %iq21_0 = arith.addi %qstep_base, %col21 : index
          %vq21_0 = memref.load %x[%iq21_0] : memref<16777216xf32>
          %dq21_0 = arith.subf %vq21_0, %mt4_0 : f32
          %eq21_0 = math.exp %dq21_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_0 = arith.addf %b21, %eq21_0 : f32
          %iq22_0 = arith.addi %qstep_base, %col22 : index
          %vq22_0 = memref.load %x[%iq22_0] : memref<16777216xf32>
          %dq22_0 = arith.subf %vq22_0, %mt4_0 : f32
          %eq22_0 = math.exp %dq22_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_0 = arith.addf %b22, %eq22_0 : f32
          %iq23_0 = arith.addi %qstep_base, %col23 : index
          %vq23_0 = memref.load %x[%iq23_0] : memref<16777216xf32>
          %dq23_0 = arith.subf %vq23_0, %mt4_0 : f32
          %eq23_0 = math.exp %dq23_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_0 = arith.addf %b23, %eq23_0 : f32
          %iq24_0 = arith.addi %qstep_base, %col24 : index
          %vq24_0 = memref.load %x[%iq24_0] : memref<16777216xf32>
          %dq24_0 = arith.subf %vq24_0, %mt4_0 : f32
          %eq24_0 = math.exp %dq24_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_0 = arith.addf %b24, %eq24_0 : f32
          %iq25_0 = arith.addi %qstep_base, %col25 : index
          %vq25_0 = memref.load %x[%iq25_0] : memref<16777216xf32>
          %dq25_0 = arith.subf %vq25_0, %mt4_0 : f32
          %eq25_0 = math.exp %dq25_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_0 = arith.addf %b25, %eq25_0 : f32
          %iq26_0 = arith.addi %qstep_base, %col26 : index
          %vq26_0 = memref.load %x[%iq26_0] : memref<16777216xf32>
          %dq26_0 = arith.subf %vq26_0, %mt4_0 : f32
          %eq26_0 = math.exp %dq26_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_0 = arith.addf %b26, %eq26_0 : f32
          %iq27_0 = arith.addi %qstep_base, %col27 : index
          %vq27_0 = memref.load %x[%iq27_0] : memref<16777216xf32>
          %dq27_0 = arith.subf %vq27_0, %mt4_0 : f32
          %eq27_0 = math.exp %dq27_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_0 = arith.addf %b27, %eq27_0 : f32
          %iq28_0 = arith.addi %qstep_base, %col28 : index
          %vq28_0 = memref.load %x[%iq28_0] : memref<16777216xf32>
          %dq28_0 = arith.subf %vq28_0, %mt4_0 : f32
          %eq28_0 = math.exp %dq28_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_0 = arith.addf %b28, %eq28_0 : f32
          %iq29_0 = arith.addi %qstep_base, %col29 : index
          %vq29_0 = memref.load %x[%iq29_0] : memref<16777216xf32>
          %dq29_0 = arith.subf %vq29_0, %mt4_0 : f32
          %eq29_0 = math.exp %dq29_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_0 = arith.addf %b29, %eq29_0 : f32
          %iq30_0 = arith.addi %qstep_base, %col30 : index
          %vq30_0 = memref.load %x[%iq30_0] : memref<16777216xf32>
          %dq30_0 = arith.subf %vq30_0, %mt4_0 : f32
          %eq30_0 = math.exp %dq30_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_0 = arith.addf %b30, %eq30_0 : f32
          %iq31_0 = arith.addi %qstep_base, %col31 : index
          %vq31_0 = memref.load %x[%iq31_0] : memref<16777216xf32>
          %dq31_0 = arith.subf %vq31_0, %mt4_0 : f32
          %eq31_0 = math.exp %dq31_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_0 = arith.addf %b31, %eq31_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0, %nq8_0, %nq9_0, %nq10_0, %nq11_0, %nq12_0, %nq13_0, %nq14_0, %nq15_0, %nq16_0, %nq17_0, %nq18_0, %nq19_0, %nq20_0, %nq21_0, %nq22_0, %nq23_0, %nq24_0, %nq25_0, %nq26_0, %nq27_0, %nq28_0, %nq29_0, %nq30_0, %nq31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s16 : f32
        %st0_1 = arith.addf %s1, %s17 : f32
        %st0_2 = arith.addf %s2, %s18 : f32
        %st0_3 = arith.addf %s3, %s19 : f32
        %st0_4 = arith.addf %s4, %s20 : f32
        %st0_5 = arith.addf %s5, %s21 : f32
        %st0_6 = arith.addf %s6, %s22 : f32
        %st0_7 = arith.addf %s7, %s23 : f32
        %st0_8 = arith.addf %s8, %s24 : f32
        %st0_9 = arith.addf %s9, %s25 : f32
        %st0_10 = arith.addf %s10, %s26 : f32
        %st0_11 = arith.addf %s11, %s27 : f32
        %st0_12 = arith.addf %s12, %s28 : f32
        %st0_13 = arith.addf %s13, %s29 : f32
        %st0_14 = arith.addf %s14, %s30 : f32
        %st0_15 = arith.addf %s15, %s31 : f32
        %st1_0 = arith.addf %st0_0, %st0_8 : f32
        %st1_1 = arith.addf %st0_1, %st0_9 : f32
        %st1_2 = arith.addf %st0_2, %st0_10 : f32
        %st1_3 = arith.addf %st0_3, %st0_11 : f32
        %st1_4 = arith.addf %st0_4, %st0_12 : f32
        %st1_5 = arith.addf %st0_5, %st0_13 : f32
        %st1_6 = arith.addf %st0_6, %st0_14 : f32
        %st1_7 = arith.addf %st0_7, %st0_15 : f32
        %st2_0 = arith.addf %st1_0, %st1_4 : f32
        %st2_1 = arith.addf %st1_1, %st1_5 : f32
        %st2_2 = arith.addf %st1_2, %st1_6 : f32
        %st2_3 = arith.addf %st1_3, %st1_7 : f32
        %st3_0 = arith.addf %st2_0, %st2_2 : f32
        %st3_1 = arith.addf %st2_1, %st2_3 : f32
        %st4_0 = arith.addf %st3_0, %st3_1 : f32
        %inverse = arith.divf %unit, %st4_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<16777216xf32>
        %difference = arith.subf %xv, %mt4_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<16777216xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @pool(%input: memref<16777216xf32>, %output: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 64 : index
    %width = arith.constant 512 : index
    %plane = arith.constant 32768 : index
    %outputs = arith.constant 8192 : index
    %inner = arith.constant 8192 : index
    %outer_pitch = arith.constant 32768 : index
    %output_width = arith.constant 256 : index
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
          %loaded = memref.load %input[%address] : memref<16777216xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_1(%input: memref<4194304xf32>, %weight: memref<73728xf32>, %output: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 8192 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 8192 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 256 : index
    %stride_h = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 32 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 31 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 256 : index
    %extent_w = arith.constant 256 : index
    %shift_w = arith.constant 255 : index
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
          %x = memref.load %input[%address] : memref<4194304xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_0(%output: memref<8388608xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<8388608xf32>
      %plane = arith.divui %i, %c8192 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<8388608xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 8192 : index
    %chw = arith.constant 1048576 : index
    %chunk = arith.constant 256 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 32 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<8388608xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<8388608xf32>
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

  func.func @bn_reduce_shifted_0(%x: memref<8388608xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 8192 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47800000 : f32
    %fdegrees = arith.constant 0x477FFF00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<8388608xf32>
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
    %fcount = arith.constant 0x47800000 : f32
    %fdegrees = arith.constant 0x477FFF00 : f32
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

  func.func @bn_apply_0(%x: memref<8388608xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 8192 : index
    %channels = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<8388608xf32>
      %mean = memref.load %save_mean[%channel] : memref<128xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<128xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<128xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<128xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row_1(%x: memref<8388608xf32>, %y: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 256 : index
    %steps = arith.constant 2 : index
    %step_pitch = arith.constant 128 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %col32 = arith.constant 32 : index
    %col33 = arith.constant 33 : index
    %col34 = arith.constant 34 : index
    %col35 = arith.constant 35 : index
    %col36 = arith.constant 36 : index
    %col37 = arith.constant 37 : index
    %col38 = arith.constant 38 : index
    %col39 = arith.constant 39 : index
    %col40 = arith.constant 40 : index
    %col41 = arith.constant 41 : index
    %col42 = arith.constant 42 : index
    %col43 = arith.constant 43 : index
    %col44 = arith.constant 44 : index
    %col45 = arith.constant 45 : index
    %col46 = arith.constant 46 : index
    %col47 = arith.constant 47 : index
    %col48 = arith.constant 48 : index
    %col49 = arith.constant 49 : index
    %col50 = arith.constant 50 : index
    %col51 = arith.constant 51 : index
    %col52 = arith.constant 52 : index
    %col53 = arith.constant 53 : index
    %col54 = arith.constant 54 : index
    %col55 = arith.constant 55 : index
    %col56 = arith.constant 56 : index
    %col57 = arith.constant 57 : index
    %col58 = arith.constant 58 : index
    %col59 = arith.constant 59 : index
    %col60 = arith.constant 60 : index
    %col61 = arith.constant 61 : index
    %col62 = arith.constant 62 : index
    %col63 = arith.constant 63 : index
    %col64 = arith.constant 64 : index
    %col65 = arith.constant 65 : index
    %col66 = arith.constant 66 : index
    %col67 = arith.constant 67 : index
    %col68 = arith.constant 68 : index
    %col69 = arith.constant 69 : index
    %col70 = arith.constant 70 : index
    %col71 = arith.constant 71 : index
    %col72 = arith.constant 72 : index
    %col73 = arith.constant 73 : index
    %col74 = arith.constant 74 : index
    %col75 = arith.constant 75 : index
    %col76 = arith.constant 76 : index
    %col77 = arith.constant 77 : index
    %col78 = arith.constant 78 : index
    %col79 = arith.constant 79 : index
    %col80 = arith.constant 80 : index
    %col81 = arith.constant 81 : index
    %col82 = arith.constant 82 : index
    %col83 = arith.constant 83 : index
    %col84 = arith.constant 84 : index
    %col85 = arith.constant 85 : index
    %col86 = arith.constant 86 : index
    %col87 = arith.constant 87 : index
    %col88 = arith.constant 88 : index
    %col89 = arith.constant 89 : index
    %col90 = arith.constant 90 : index
    %col91 = arith.constant 91 : index
    %col92 = arith.constant 92 : index
    %col93 = arith.constant 93 : index
    %col94 = arith.constant 94 : index
    %col95 = arith.constant 95 : index
    %col96 = arith.constant 96 : index
    %col97 = arith.constant 97 : index
    %col98 = arith.constant 98 : index
    %col99 = arith.constant 99 : index
    %col100 = arith.constant 100 : index
    %col101 = arith.constant 101 : index
    %col102 = arith.constant 102 : index
    %col103 = arith.constant 103 : index
    %col104 = arith.constant 104 : index
    %col105 = arith.constant 105 : index
    %col106 = arith.constant 106 : index
    %col107 = arith.constant 107 : index
    %col108 = arith.constant 108 : index
    %col109 = arith.constant 109 : index
    %col110 = arith.constant 110 : index
    %col111 = arith.constant 111 : index
    %col112 = arith.constant 112 : index
    %col113 = arith.constant 113 : index
    %col114 = arith.constant 114 : index
    %col115 = arith.constant 115 : index
    %col116 = arith.constant 116 : index
    %col117 = arith.constant 117 : index
    %col118 = arith.constant 118 : index
    %col119 = arith.constant 119 : index
    %col120 = arith.constant 120 : index
    %col121 = arith.constant 121 : index
    %col122 = arith.constant 122 : index
    %col123 = arith.constant 123 : index
    %col124 = arith.constant 124 : index
    %col125 = arith.constant 125 : index
    %col126 = arith.constant 126 : index
    %col127 = arith.constant 127 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15, %m16, %m17, %m18, %m19, %m20, %m21, %m22, %m23, %m24, %m25, %m26, %m27, %m28, %m29, %m30, %m31 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity, %a16 = %negative_infinity, %a17 = %negative_infinity, %a18 = %negative_infinity, %a19 = %negative_infinity, %a20 = %negative_infinity, %a21 = %negative_infinity, %a22 = %negative_infinity, %a23 = %negative_infinity, %a24 = %negative_infinity, %a25 = %negative_infinity, %a26 = %negative_infinity, %a27 = %negative_infinity, %a28 = %negative_infinity, %a29 = %negative_infinity, %a30 = %negative_infinity, %a31 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<8388608xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<8388608xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip0_2 = arith.addi %pstep_base, %col2 : index
          %vp0_2 = memref.load %x[%ip0_2] : memref<8388608xf32>
          %gtp0_2 = arith.cmpf ogt, %vp0_2, %np0_1 : f32
          %unp0_2 = arith.cmpf uno, %vp0_2, %vp0_2 : f32
          %orp0_2 = arith.select %gtp0_2, %vp0_2, %np0_1 : f32
          %np0_2 = arith.select %unp0_2, %vp0_2, %orp0_2 : f32
          %ip0_3 = arith.addi %pstep_base, %col3 : index
          %vp0_3 = memref.load %x[%ip0_3] : memref<8388608xf32>
          %gtp0_3 = arith.cmpf ogt, %vp0_3, %np0_2 : f32
          %unp0_3 = arith.cmpf uno, %vp0_3, %vp0_3 : f32
          %orp0_3 = arith.select %gtp0_3, %vp0_3, %np0_2 : f32
          %np0_3 = arith.select %unp0_3, %vp0_3, %orp0_3 : f32
          %ip1_0 = arith.addi %pstep_base, %col4 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<8388608xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col5 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<8388608xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip1_2 = arith.addi %pstep_base, %col6 : index
          %vp1_2 = memref.load %x[%ip1_2] : memref<8388608xf32>
          %gtp1_2 = arith.cmpf ogt, %vp1_2, %np1_1 : f32
          %unp1_2 = arith.cmpf uno, %vp1_2, %vp1_2 : f32
          %orp1_2 = arith.select %gtp1_2, %vp1_2, %np1_1 : f32
          %np1_2 = arith.select %unp1_2, %vp1_2, %orp1_2 : f32
          %ip1_3 = arith.addi %pstep_base, %col7 : index
          %vp1_3 = memref.load %x[%ip1_3] : memref<8388608xf32>
          %gtp1_3 = arith.cmpf ogt, %vp1_3, %np1_2 : f32
          %unp1_3 = arith.cmpf uno, %vp1_3, %vp1_3 : f32
          %orp1_3 = arith.select %gtp1_3, %vp1_3, %np1_2 : f32
          %np1_3 = arith.select %unp1_3, %vp1_3, %orp1_3 : f32
          %ip2_0 = arith.addi %pstep_base, %col8 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<8388608xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col9 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<8388608xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip2_2 = arith.addi %pstep_base, %col10 : index
          %vp2_2 = memref.load %x[%ip2_2] : memref<8388608xf32>
          %gtp2_2 = arith.cmpf ogt, %vp2_2, %np2_1 : f32
          %unp2_2 = arith.cmpf uno, %vp2_2, %vp2_2 : f32
          %orp2_2 = arith.select %gtp2_2, %vp2_2, %np2_1 : f32
          %np2_2 = arith.select %unp2_2, %vp2_2, %orp2_2 : f32
          %ip2_3 = arith.addi %pstep_base, %col11 : index
          %vp2_3 = memref.load %x[%ip2_3] : memref<8388608xf32>
          %gtp2_3 = arith.cmpf ogt, %vp2_3, %np2_2 : f32
          %unp2_3 = arith.cmpf uno, %vp2_3, %vp2_3 : f32
          %orp2_3 = arith.select %gtp2_3, %vp2_3, %np2_2 : f32
          %np2_3 = arith.select %unp2_3, %vp2_3, %orp2_3 : f32
          %ip3_0 = arith.addi %pstep_base, %col12 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<8388608xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col13 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<8388608xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip3_2 = arith.addi %pstep_base, %col14 : index
          %vp3_2 = memref.load %x[%ip3_2] : memref<8388608xf32>
          %gtp3_2 = arith.cmpf ogt, %vp3_2, %np3_1 : f32
          %unp3_2 = arith.cmpf uno, %vp3_2, %vp3_2 : f32
          %orp3_2 = arith.select %gtp3_2, %vp3_2, %np3_1 : f32
          %np3_2 = arith.select %unp3_2, %vp3_2, %orp3_2 : f32
          %ip3_3 = arith.addi %pstep_base, %col15 : index
          %vp3_3 = memref.load %x[%ip3_3] : memref<8388608xf32>
          %gtp3_3 = arith.cmpf ogt, %vp3_3, %np3_2 : f32
          %unp3_3 = arith.cmpf uno, %vp3_3, %vp3_3 : f32
          %orp3_3 = arith.select %gtp3_3, %vp3_3, %np3_2 : f32
          %np3_3 = arith.select %unp3_3, %vp3_3, %orp3_3 : f32
          %ip4_0 = arith.addi %pstep_base, %col16 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<8388608xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col17 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<8388608xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip4_2 = arith.addi %pstep_base, %col18 : index
          %vp4_2 = memref.load %x[%ip4_2] : memref<8388608xf32>
          %gtp4_2 = arith.cmpf ogt, %vp4_2, %np4_1 : f32
          %unp4_2 = arith.cmpf uno, %vp4_2, %vp4_2 : f32
          %orp4_2 = arith.select %gtp4_2, %vp4_2, %np4_1 : f32
          %np4_2 = arith.select %unp4_2, %vp4_2, %orp4_2 : f32
          %ip4_3 = arith.addi %pstep_base, %col19 : index
          %vp4_3 = memref.load %x[%ip4_3] : memref<8388608xf32>
          %gtp4_3 = arith.cmpf ogt, %vp4_3, %np4_2 : f32
          %unp4_3 = arith.cmpf uno, %vp4_3, %vp4_3 : f32
          %orp4_3 = arith.select %gtp4_3, %vp4_3, %np4_2 : f32
          %np4_3 = arith.select %unp4_3, %vp4_3, %orp4_3 : f32
          %ip5_0 = arith.addi %pstep_base, %col20 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<8388608xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col21 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<8388608xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip5_2 = arith.addi %pstep_base, %col22 : index
          %vp5_2 = memref.load %x[%ip5_2] : memref<8388608xf32>
          %gtp5_2 = arith.cmpf ogt, %vp5_2, %np5_1 : f32
          %unp5_2 = arith.cmpf uno, %vp5_2, %vp5_2 : f32
          %orp5_2 = arith.select %gtp5_2, %vp5_2, %np5_1 : f32
          %np5_2 = arith.select %unp5_2, %vp5_2, %orp5_2 : f32
          %ip5_3 = arith.addi %pstep_base, %col23 : index
          %vp5_3 = memref.load %x[%ip5_3] : memref<8388608xf32>
          %gtp5_3 = arith.cmpf ogt, %vp5_3, %np5_2 : f32
          %unp5_3 = arith.cmpf uno, %vp5_3, %vp5_3 : f32
          %orp5_3 = arith.select %gtp5_3, %vp5_3, %np5_2 : f32
          %np5_3 = arith.select %unp5_3, %vp5_3, %orp5_3 : f32
          %ip6_0 = arith.addi %pstep_base, %col24 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<8388608xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col25 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<8388608xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip6_2 = arith.addi %pstep_base, %col26 : index
          %vp6_2 = memref.load %x[%ip6_2] : memref<8388608xf32>
          %gtp6_2 = arith.cmpf ogt, %vp6_2, %np6_1 : f32
          %unp6_2 = arith.cmpf uno, %vp6_2, %vp6_2 : f32
          %orp6_2 = arith.select %gtp6_2, %vp6_2, %np6_1 : f32
          %np6_2 = arith.select %unp6_2, %vp6_2, %orp6_2 : f32
          %ip6_3 = arith.addi %pstep_base, %col27 : index
          %vp6_3 = memref.load %x[%ip6_3] : memref<8388608xf32>
          %gtp6_3 = arith.cmpf ogt, %vp6_3, %np6_2 : f32
          %unp6_3 = arith.cmpf uno, %vp6_3, %vp6_3 : f32
          %orp6_3 = arith.select %gtp6_3, %vp6_3, %np6_2 : f32
          %np6_3 = arith.select %unp6_3, %vp6_3, %orp6_3 : f32
          %ip7_0 = arith.addi %pstep_base, %col28 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<8388608xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col29 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<8388608xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip7_2 = arith.addi %pstep_base, %col30 : index
          %vp7_2 = memref.load %x[%ip7_2] : memref<8388608xf32>
          %gtp7_2 = arith.cmpf ogt, %vp7_2, %np7_1 : f32
          %unp7_2 = arith.cmpf uno, %vp7_2, %vp7_2 : f32
          %orp7_2 = arith.select %gtp7_2, %vp7_2, %np7_1 : f32
          %np7_2 = arith.select %unp7_2, %vp7_2, %orp7_2 : f32
          %ip7_3 = arith.addi %pstep_base, %col31 : index
          %vp7_3 = memref.load %x[%ip7_3] : memref<8388608xf32>
          %gtp7_3 = arith.cmpf ogt, %vp7_3, %np7_2 : f32
          %unp7_3 = arith.cmpf uno, %vp7_3, %vp7_3 : f32
          %orp7_3 = arith.select %gtp7_3, %vp7_3, %np7_2 : f32
          %np7_3 = arith.select %unp7_3, %vp7_3, %orp7_3 : f32
          %ip8_0 = arith.addi %pstep_base, %col32 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<8388608xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip8_1 = arith.addi %pstep_base, %col33 : index
          %vp8_1 = memref.load %x[%ip8_1] : memref<8388608xf32>
          %gtp8_1 = arith.cmpf ogt, %vp8_1, %np8_0 : f32
          %unp8_1 = arith.cmpf uno, %vp8_1, %vp8_1 : f32
          %orp8_1 = arith.select %gtp8_1, %vp8_1, %np8_0 : f32
          %np8_1 = arith.select %unp8_1, %vp8_1, %orp8_1 : f32
          %ip8_2 = arith.addi %pstep_base, %col34 : index
          %vp8_2 = memref.load %x[%ip8_2] : memref<8388608xf32>
          %gtp8_2 = arith.cmpf ogt, %vp8_2, %np8_1 : f32
          %unp8_2 = arith.cmpf uno, %vp8_2, %vp8_2 : f32
          %orp8_2 = arith.select %gtp8_2, %vp8_2, %np8_1 : f32
          %np8_2 = arith.select %unp8_2, %vp8_2, %orp8_2 : f32
          %ip8_3 = arith.addi %pstep_base, %col35 : index
          %vp8_3 = memref.load %x[%ip8_3] : memref<8388608xf32>
          %gtp8_3 = arith.cmpf ogt, %vp8_3, %np8_2 : f32
          %unp8_3 = arith.cmpf uno, %vp8_3, %vp8_3 : f32
          %orp8_3 = arith.select %gtp8_3, %vp8_3, %np8_2 : f32
          %np8_3 = arith.select %unp8_3, %vp8_3, %orp8_3 : f32
          %ip9_0 = arith.addi %pstep_base, %col36 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<8388608xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip9_1 = arith.addi %pstep_base, %col37 : index
          %vp9_1 = memref.load %x[%ip9_1] : memref<8388608xf32>
          %gtp9_1 = arith.cmpf ogt, %vp9_1, %np9_0 : f32
          %unp9_1 = arith.cmpf uno, %vp9_1, %vp9_1 : f32
          %orp9_1 = arith.select %gtp9_1, %vp9_1, %np9_0 : f32
          %np9_1 = arith.select %unp9_1, %vp9_1, %orp9_1 : f32
          %ip9_2 = arith.addi %pstep_base, %col38 : index
          %vp9_2 = memref.load %x[%ip9_2] : memref<8388608xf32>
          %gtp9_2 = arith.cmpf ogt, %vp9_2, %np9_1 : f32
          %unp9_2 = arith.cmpf uno, %vp9_2, %vp9_2 : f32
          %orp9_2 = arith.select %gtp9_2, %vp9_2, %np9_1 : f32
          %np9_2 = arith.select %unp9_2, %vp9_2, %orp9_2 : f32
          %ip9_3 = arith.addi %pstep_base, %col39 : index
          %vp9_3 = memref.load %x[%ip9_3] : memref<8388608xf32>
          %gtp9_3 = arith.cmpf ogt, %vp9_3, %np9_2 : f32
          %unp9_3 = arith.cmpf uno, %vp9_3, %vp9_3 : f32
          %orp9_3 = arith.select %gtp9_3, %vp9_3, %np9_2 : f32
          %np9_3 = arith.select %unp9_3, %vp9_3, %orp9_3 : f32
          %ip10_0 = arith.addi %pstep_base, %col40 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<8388608xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip10_1 = arith.addi %pstep_base, %col41 : index
          %vp10_1 = memref.load %x[%ip10_1] : memref<8388608xf32>
          %gtp10_1 = arith.cmpf ogt, %vp10_1, %np10_0 : f32
          %unp10_1 = arith.cmpf uno, %vp10_1, %vp10_1 : f32
          %orp10_1 = arith.select %gtp10_1, %vp10_1, %np10_0 : f32
          %np10_1 = arith.select %unp10_1, %vp10_1, %orp10_1 : f32
          %ip10_2 = arith.addi %pstep_base, %col42 : index
          %vp10_2 = memref.load %x[%ip10_2] : memref<8388608xf32>
          %gtp10_2 = arith.cmpf ogt, %vp10_2, %np10_1 : f32
          %unp10_2 = arith.cmpf uno, %vp10_2, %vp10_2 : f32
          %orp10_2 = arith.select %gtp10_2, %vp10_2, %np10_1 : f32
          %np10_2 = arith.select %unp10_2, %vp10_2, %orp10_2 : f32
          %ip10_3 = arith.addi %pstep_base, %col43 : index
          %vp10_3 = memref.load %x[%ip10_3] : memref<8388608xf32>
          %gtp10_3 = arith.cmpf ogt, %vp10_3, %np10_2 : f32
          %unp10_3 = arith.cmpf uno, %vp10_3, %vp10_3 : f32
          %orp10_3 = arith.select %gtp10_3, %vp10_3, %np10_2 : f32
          %np10_3 = arith.select %unp10_3, %vp10_3, %orp10_3 : f32
          %ip11_0 = arith.addi %pstep_base, %col44 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<8388608xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip11_1 = arith.addi %pstep_base, %col45 : index
          %vp11_1 = memref.load %x[%ip11_1] : memref<8388608xf32>
          %gtp11_1 = arith.cmpf ogt, %vp11_1, %np11_0 : f32
          %unp11_1 = arith.cmpf uno, %vp11_1, %vp11_1 : f32
          %orp11_1 = arith.select %gtp11_1, %vp11_1, %np11_0 : f32
          %np11_1 = arith.select %unp11_1, %vp11_1, %orp11_1 : f32
          %ip11_2 = arith.addi %pstep_base, %col46 : index
          %vp11_2 = memref.load %x[%ip11_2] : memref<8388608xf32>
          %gtp11_2 = arith.cmpf ogt, %vp11_2, %np11_1 : f32
          %unp11_2 = arith.cmpf uno, %vp11_2, %vp11_2 : f32
          %orp11_2 = arith.select %gtp11_2, %vp11_2, %np11_1 : f32
          %np11_2 = arith.select %unp11_2, %vp11_2, %orp11_2 : f32
          %ip11_3 = arith.addi %pstep_base, %col47 : index
          %vp11_3 = memref.load %x[%ip11_3] : memref<8388608xf32>
          %gtp11_3 = arith.cmpf ogt, %vp11_3, %np11_2 : f32
          %unp11_3 = arith.cmpf uno, %vp11_3, %vp11_3 : f32
          %orp11_3 = arith.select %gtp11_3, %vp11_3, %np11_2 : f32
          %np11_3 = arith.select %unp11_3, %vp11_3, %orp11_3 : f32
          %ip12_0 = arith.addi %pstep_base, %col48 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<8388608xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip12_1 = arith.addi %pstep_base, %col49 : index
          %vp12_1 = memref.load %x[%ip12_1] : memref<8388608xf32>
          %gtp12_1 = arith.cmpf ogt, %vp12_1, %np12_0 : f32
          %unp12_1 = arith.cmpf uno, %vp12_1, %vp12_1 : f32
          %orp12_1 = arith.select %gtp12_1, %vp12_1, %np12_0 : f32
          %np12_1 = arith.select %unp12_1, %vp12_1, %orp12_1 : f32
          %ip12_2 = arith.addi %pstep_base, %col50 : index
          %vp12_2 = memref.load %x[%ip12_2] : memref<8388608xf32>
          %gtp12_2 = arith.cmpf ogt, %vp12_2, %np12_1 : f32
          %unp12_2 = arith.cmpf uno, %vp12_2, %vp12_2 : f32
          %orp12_2 = arith.select %gtp12_2, %vp12_2, %np12_1 : f32
          %np12_2 = arith.select %unp12_2, %vp12_2, %orp12_2 : f32
          %ip12_3 = arith.addi %pstep_base, %col51 : index
          %vp12_3 = memref.load %x[%ip12_3] : memref<8388608xf32>
          %gtp12_3 = arith.cmpf ogt, %vp12_3, %np12_2 : f32
          %unp12_3 = arith.cmpf uno, %vp12_3, %vp12_3 : f32
          %orp12_3 = arith.select %gtp12_3, %vp12_3, %np12_2 : f32
          %np12_3 = arith.select %unp12_3, %vp12_3, %orp12_3 : f32
          %ip13_0 = arith.addi %pstep_base, %col52 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<8388608xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip13_1 = arith.addi %pstep_base, %col53 : index
          %vp13_1 = memref.load %x[%ip13_1] : memref<8388608xf32>
          %gtp13_1 = arith.cmpf ogt, %vp13_1, %np13_0 : f32
          %unp13_1 = arith.cmpf uno, %vp13_1, %vp13_1 : f32
          %orp13_1 = arith.select %gtp13_1, %vp13_1, %np13_0 : f32
          %np13_1 = arith.select %unp13_1, %vp13_1, %orp13_1 : f32
          %ip13_2 = arith.addi %pstep_base, %col54 : index
          %vp13_2 = memref.load %x[%ip13_2] : memref<8388608xf32>
          %gtp13_2 = arith.cmpf ogt, %vp13_2, %np13_1 : f32
          %unp13_2 = arith.cmpf uno, %vp13_2, %vp13_2 : f32
          %orp13_2 = arith.select %gtp13_2, %vp13_2, %np13_1 : f32
          %np13_2 = arith.select %unp13_2, %vp13_2, %orp13_2 : f32
          %ip13_3 = arith.addi %pstep_base, %col55 : index
          %vp13_3 = memref.load %x[%ip13_3] : memref<8388608xf32>
          %gtp13_3 = arith.cmpf ogt, %vp13_3, %np13_2 : f32
          %unp13_3 = arith.cmpf uno, %vp13_3, %vp13_3 : f32
          %orp13_3 = arith.select %gtp13_3, %vp13_3, %np13_2 : f32
          %np13_3 = arith.select %unp13_3, %vp13_3, %orp13_3 : f32
          %ip14_0 = arith.addi %pstep_base, %col56 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<8388608xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip14_1 = arith.addi %pstep_base, %col57 : index
          %vp14_1 = memref.load %x[%ip14_1] : memref<8388608xf32>
          %gtp14_1 = arith.cmpf ogt, %vp14_1, %np14_0 : f32
          %unp14_1 = arith.cmpf uno, %vp14_1, %vp14_1 : f32
          %orp14_1 = arith.select %gtp14_1, %vp14_1, %np14_0 : f32
          %np14_1 = arith.select %unp14_1, %vp14_1, %orp14_1 : f32
          %ip14_2 = arith.addi %pstep_base, %col58 : index
          %vp14_2 = memref.load %x[%ip14_2] : memref<8388608xf32>
          %gtp14_2 = arith.cmpf ogt, %vp14_2, %np14_1 : f32
          %unp14_2 = arith.cmpf uno, %vp14_2, %vp14_2 : f32
          %orp14_2 = arith.select %gtp14_2, %vp14_2, %np14_1 : f32
          %np14_2 = arith.select %unp14_2, %vp14_2, %orp14_2 : f32
          %ip14_3 = arith.addi %pstep_base, %col59 : index
          %vp14_3 = memref.load %x[%ip14_3] : memref<8388608xf32>
          %gtp14_3 = arith.cmpf ogt, %vp14_3, %np14_2 : f32
          %unp14_3 = arith.cmpf uno, %vp14_3, %vp14_3 : f32
          %orp14_3 = arith.select %gtp14_3, %vp14_3, %np14_2 : f32
          %np14_3 = arith.select %unp14_3, %vp14_3, %orp14_3 : f32
          %ip15_0 = arith.addi %pstep_base, %col60 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<8388608xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip15_1 = arith.addi %pstep_base, %col61 : index
          %vp15_1 = memref.load %x[%ip15_1] : memref<8388608xf32>
          %gtp15_1 = arith.cmpf ogt, %vp15_1, %np15_0 : f32
          %unp15_1 = arith.cmpf uno, %vp15_1, %vp15_1 : f32
          %orp15_1 = arith.select %gtp15_1, %vp15_1, %np15_0 : f32
          %np15_1 = arith.select %unp15_1, %vp15_1, %orp15_1 : f32
          %ip15_2 = arith.addi %pstep_base, %col62 : index
          %vp15_2 = memref.load %x[%ip15_2] : memref<8388608xf32>
          %gtp15_2 = arith.cmpf ogt, %vp15_2, %np15_1 : f32
          %unp15_2 = arith.cmpf uno, %vp15_2, %vp15_2 : f32
          %orp15_2 = arith.select %gtp15_2, %vp15_2, %np15_1 : f32
          %np15_2 = arith.select %unp15_2, %vp15_2, %orp15_2 : f32
          %ip15_3 = arith.addi %pstep_base, %col63 : index
          %vp15_3 = memref.load %x[%ip15_3] : memref<8388608xf32>
          %gtp15_3 = arith.cmpf ogt, %vp15_3, %np15_2 : f32
          %unp15_3 = arith.cmpf uno, %vp15_3, %vp15_3 : f32
          %orp15_3 = arith.select %gtp15_3, %vp15_3, %np15_2 : f32
          %np15_3 = arith.select %unp15_3, %vp15_3, %orp15_3 : f32
          %ip16_0 = arith.addi %pstep_base, %col64 : index
          %vp16_0 = memref.load %x[%ip16_0] : memref<8388608xf32>
          %gtp16_0 = arith.cmpf ogt, %vp16_0, %a16 : f32
          %unp16_0 = arith.cmpf uno, %vp16_0, %vp16_0 : f32
          %orp16_0 = arith.select %gtp16_0, %vp16_0, %a16 : f32
          %np16_0 = arith.select %unp16_0, %vp16_0, %orp16_0 : f32
          %ip16_1 = arith.addi %pstep_base, %col65 : index
          %vp16_1 = memref.load %x[%ip16_1] : memref<8388608xf32>
          %gtp16_1 = arith.cmpf ogt, %vp16_1, %np16_0 : f32
          %unp16_1 = arith.cmpf uno, %vp16_1, %vp16_1 : f32
          %orp16_1 = arith.select %gtp16_1, %vp16_1, %np16_0 : f32
          %np16_1 = arith.select %unp16_1, %vp16_1, %orp16_1 : f32
          %ip16_2 = arith.addi %pstep_base, %col66 : index
          %vp16_2 = memref.load %x[%ip16_2] : memref<8388608xf32>
          %gtp16_2 = arith.cmpf ogt, %vp16_2, %np16_1 : f32
          %unp16_2 = arith.cmpf uno, %vp16_2, %vp16_2 : f32
          %orp16_2 = arith.select %gtp16_2, %vp16_2, %np16_1 : f32
          %np16_2 = arith.select %unp16_2, %vp16_2, %orp16_2 : f32
          %ip16_3 = arith.addi %pstep_base, %col67 : index
          %vp16_3 = memref.load %x[%ip16_3] : memref<8388608xf32>
          %gtp16_3 = arith.cmpf ogt, %vp16_3, %np16_2 : f32
          %unp16_3 = arith.cmpf uno, %vp16_3, %vp16_3 : f32
          %orp16_3 = arith.select %gtp16_3, %vp16_3, %np16_2 : f32
          %np16_3 = arith.select %unp16_3, %vp16_3, %orp16_3 : f32
          %ip17_0 = arith.addi %pstep_base, %col68 : index
          %vp17_0 = memref.load %x[%ip17_0] : memref<8388608xf32>
          %gtp17_0 = arith.cmpf ogt, %vp17_0, %a17 : f32
          %unp17_0 = arith.cmpf uno, %vp17_0, %vp17_0 : f32
          %orp17_0 = arith.select %gtp17_0, %vp17_0, %a17 : f32
          %np17_0 = arith.select %unp17_0, %vp17_0, %orp17_0 : f32
          %ip17_1 = arith.addi %pstep_base, %col69 : index
          %vp17_1 = memref.load %x[%ip17_1] : memref<8388608xf32>
          %gtp17_1 = arith.cmpf ogt, %vp17_1, %np17_0 : f32
          %unp17_1 = arith.cmpf uno, %vp17_1, %vp17_1 : f32
          %orp17_1 = arith.select %gtp17_1, %vp17_1, %np17_0 : f32
          %np17_1 = arith.select %unp17_1, %vp17_1, %orp17_1 : f32
          %ip17_2 = arith.addi %pstep_base, %col70 : index
          %vp17_2 = memref.load %x[%ip17_2] : memref<8388608xf32>
          %gtp17_2 = arith.cmpf ogt, %vp17_2, %np17_1 : f32
          %unp17_2 = arith.cmpf uno, %vp17_2, %vp17_2 : f32
          %orp17_2 = arith.select %gtp17_2, %vp17_2, %np17_1 : f32
          %np17_2 = arith.select %unp17_2, %vp17_2, %orp17_2 : f32
          %ip17_3 = arith.addi %pstep_base, %col71 : index
          %vp17_3 = memref.load %x[%ip17_3] : memref<8388608xf32>
          %gtp17_3 = arith.cmpf ogt, %vp17_3, %np17_2 : f32
          %unp17_3 = arith.cmpf uno, %vp17_3, %vp17_3 : f32
          %orp17_3 = arith.select %gtp17_3, %vp17_3, %np17_2 : f32
          %np17_3 = arith.select %unp17_3, %vp17_3, %orp17_3 : f32
          %ip18_0 = arith.addi %pstep_base, %col72 : index
          %vp18_0 = memref.load %x[%ip18_0] : memref<8388608xf32>
          %gtp18_0 = arith.cmpf ogt, %vp18_0, %a18 : f32
          %unp18_0 = arith.cmpf uno, %vp18_0, %vp18_0 : f32
          %orp18_0 = arith.select %gtp18_0, %vp18_0, %a18 : f32
          %np18_0 = arith.select %unp18_0, %vp18_0, %orp18_0 : f32
          %ip18_1 = arith.addi %pstep_base, %col73 : index
          %vp18_1 = memref.load %x[%ip18_1] : memref<8388608xf32>
          %gtp18_1 = arith.cmpf ogt, %vp18_1, %np18_0 : f32
          %unp18_1 = arith.cmpf uno, %vp18_1, %vp18_1 : f32
          %orp18_1 = arith.select %gtp18_1, %vp18_1, %np18_0 : f32
          %np18_1 = arith.select %unp18_1, %vp18_1, %orp18_1 : f32
          %ip18_2 = arith.addi %pstep_base, %col74 : index
          %vp18_2 = memref.load %x[%ip18_2] : memref<8388608xf32>
          %gtp18_2 = arith.cmpf ogt, %vp18_2, %np18_1 : f32
          %unp18_2 = arith.cmpf uno, %vp18_2, %vp18_2 : f32
          %orp18_2 = arith.select %gtp18_2, %vp18_2, %np18_1 : f32
          %np18_2 = arith.select %unp18_2, %vp18_2, %orp18_2 : f32
          %ip18_3 = arith.addi %pstep_base, %col75 : index
          %vp18_3 = memref.load %x[%ip18_3] : memref<8388608xf32>
          %gtp18_3 = arith.cmpf ogt, %vp18_3, %np18_2 : f32
          %unp18_3 = arith.cmpf uno, %vp18_3, %vp18_3 : f32
          %orp18_3 = arith.select %gtp18_3, %vp18_3, %np18_2 : f32
          %np18_3 = arith.select %unp18_3, %vp18_3, %orp18_3 : f32
          %ip19_0 = arith.addi %pstep_base, %col76 : index
          %vp19_0 = memref.load %x[%ip19_0] : memref<8388608xf32>
          %gtp19_0 = arith.cmpf ogt, %vp19_0, %a19 : f32
          %unp19_0 = arith.cmpf uno, %vp19_0, %vp19_0 : f32
          %orp19_0 = arith.select %gtp19_0, %vp19_0, %a19 : f32
          %np19_0 = arith.select %unp19_0, %vp19_0, %orp19_0 : f32
          %ip19_1 = arith.addi %pstep_base, %col77 : index
          %vp19_1 = memref.load %x[%ip19_1] : memref<8388608xf32>
          %gtp19_1 = arith.cmpf ogt, %vp19_1, %np19_0 : f32
          %unp19_1 = arith.cmpf uno, %vp19_1, %vp19_1 : f32
          %orp19_1 = arith.select %gtp19_1, %vp19_1, %np19_0 : f32
          %np19_1 = arith.select %unp19_1, %vp19_1, %orp19_1 : f32
          %ip19_2 = arith.addi %pstep_base, %col78 : index
          %vp19_2 = memref.load %x[%ip19_2] : memref<8388608xf32>
          %gtp19_2 = arith.cmpf ogt, %vp19_2, %np19_1 : f32
          %unp19_2 = arith.cmpf uno, %vp19_2, %vp19_2 : f32
          %orp19_2 = arith.select %gtp19_2, %vp19_2, %np19_1 : f32
          %np19_2 = arith.select %unp19_2, %vp19_2, %orp19_2 : f32
          %ip19_3 = arith.addi %pstep_base, %col79 : index
          %vp19_3 = memref.load %x[%ip19_3] : memref<8388608xf32>
          %gtp19_3 = arith.cmpf ogt, %vp19_3, %np19_2 : f32
          %unp19_3 = arith.cmpf uno, %vp19_3, %vp19_3 : f32
          %orp19_3 = arith.select %gtp19_3, %vp19_3, %np19_2 : f32
          %np19_3 = arith.select %unp19_3, %vp19_3, %orp19_3 : f32
          %ip20_0 = arith.addi %pstep_base, %col80 : index
          %vp20_0 = memref.load %x[%ip20_0] : memref<8388608xf32>
          %gtp20_0 = arith.cmpf ogt, %vp20_0, %a20 : f32
          %unp20_0 = arith.cmpf uno, %vp20_0, %vp20_0 : f32
          %orp20_0 = arith.select %gtp20_0, %vp20_0, %a20 : f32
          %np20_0 = arith.select %unp20_0, %vp20_0, %orp20_0 : f32
          %ip20_1 = arith.addi %pstep_base, %col81 : index
          %vp20_1 = memref.load %x[%ip20_1] : memref<8388608xf32>
          %gtp20_1 = arith.cmpf ogt, %vp20_1, %np20_0 : f32
          %unp20_1 = arith.cmpf uno, %vp20_1, %vp20_1 : f32
          %orp20_1 = arith.select %gtp20_1, %vp20_1, %np20_0 : f32
          %np20_1 = arith.select %unp20_1, %vp20_1, %orp20_1 : f32
          %ip20_2 = arith.addi %pstep_base, %col82 : index
          %vp20_2 = memref.load %x[%ip20_2] : memref<8388608xf32>
          %gtp20_2 = arith.cmpf ogt, %vp20_2, %np20_1 : f32
          %unp20_2 = arith.cmpf uno, %vp20_2, %vp20_2 : f32
          %orp20_2 = arith.select %gtp20_2, %vp20_2, %np20_1 : f32
          %np20_2 = arith.select %unp20_2, %vp20_2, %orp20_2 : f32
          %ip20_3 = arith.addi %pstep_base, %col83 : index
          %vp20_3 = memref.load %x[%ip20_3] : memref<8388608xf32>
          %gtp20_3 = arith.cmpf ogt, %vp20_3, %np20_2 : f32
          %unp20_3 = arith.cmpf uno, %vp20_3, %vp20_3 : f32
          %orp20_3 = arith.select %gtp20_3, %vp20_3, %np20_2 : f32
          %np20_3 = arith.select %unp20_3, %vp20_3, %orp20_3 : f32
          %ip21_0 = arith.addi %pstep_base, %col84 : index
          %vp21_0 = memref.load %x[%ip21_0] : memref<8388608xf32>
          %gtp21_0 = arith.cmpf ogt, %vp21_0, %a21 : f32
          %unp21_0 = arith.cmpf uno, %vp21_0, %vp21_0 : f32
          %orp21_0 = arith.select %gtp21_0, %vp21_0, %a21 : f32
          %np21_0 = arith.select %unp21_0, %vp21_0, %orp21_0 : f32
          %ip21_1 = arith.addi %pstep_base, %col85 : index
          %vp21_1 = memref.load %x[%ip21_1] : memref<8388608xf32>
          %gtp21_1 = arith.cmpf ogt, %vp21_1, %np21_0 : f32
          %unp21_1 = arith.cmpf uno, %vp21_1, %vp21_1 : f32
          %orp21_1 = arith.select %gtp21_1, %vp21_1, %np21_0 : f32
          %np21_1 = arith.select %unp21_1, %vp21_1, %orp21_1 : f32
          %ip21_2 = arith.addi %pstep_base, %col86 : index
          %vp21_2 = memref.load %x[%ip21_2] : memref<8388608xf32>
          %gtp21_2 = arith.cmpf ogt, %vp21_2, %np21_1 : f32
          %unp21_2 = arith.cmpf uno, %vp21_2, %vp21_2 : f32
          %orp21_2 = arith.select %gtp21_2, %vp21_2, %np21_1 : f32
          %np21_2 = arith.select %unp21_2, %vp21_2, %orp21_2 : f32
          %ip21_3 = arith.addi %pstep_base, %col87 : index
          %vp21_3 = memref.load %x[%ip21_3] : memref<8388608xf32>
          %gtp21_3 = arith.cmpf ogt, %vp21_3, %np21_2 : f32
          %unp21_3 = arith.cmpf uno, %vp21_3, %vp21_3 : f32
          %orp21_3 = arith.select %gtp21_3, %vp21_3, %np21_2 : f32
          %np21_3 = arith.select %unp21_3, %vp21_3, %orp21_3 : f32
          %ip22_0 = arith.addi %pstep_base, %col88 : index
          %vp22_0 = memref.load %x[%ip22_0] : memref<8388608xf32>
          %gtp22_0 = arith.cmpf ogt, %vp22_0, %a22 : f32
          %unp22_0 = arith.cmpf uno, %vp22_0, %vp22_0 : f32
          %orp22_0 = arith.select %gtp22_0, %vp22_0, %a22 : f32
          %np22_0 = arith.select %unp22_0, %vp22_0, %orp22_0 : f32
          %ip22_1 = arith.addi %pstep_base, %col89 : index
          %vp22_1 = memref.load %x[%ip22_1] : memref<8388608xf32>
          %gtp22_1 = arith.cmpf ogt, %vp22_1, %np22_0 : f32
          %unp22_1 = arith.cmpf uno, %vp22_1, %vp22_1 : f32
          %orp22_1 = arith.select %gtp22_1, %vp22_1, %np22_0 : f32
          %np22_1 = arith.select %unp22_1, %vp22_1, %orp22_1 : f32
          %ip22_2 = arith.addi %pstep_base, %col90 : index
          %vp22_2 = memref.load %x[%ip22_2] : memref<8388608xf32>
          %gtp22_2 = arith.cmpf ogt, %vp22_2, %np22_1 : f32
          %unp22_2 = arith.cmpf uno, %vp22_2, %vp22_2 : f32
          %orp22_2 = arith.select %gtp22_2, %vp22_2, %np22_1 : f32
          %np22_2 = arith.select %unp22_2, %vp22_2, %orp22_2 : f32
          %ip22_3 = arith.addi %pstep_base, %col91 : index
          %vp22_3 = memref.load %x[%ip22_3] : memref<8388608xf32>
          %gtp22_3 = arith.cmpf ogt, %vp22_3, %np22_2 : f32
          %unp22_3 = arith.cmpf uno, %vp22_3, %vp22_3 : f32
          %orp22_3 = arith.select %gtp22_3, %vp22_3, %np22_2 : f32
          %np22_3 = arith.select %unp22_3, %vp22_3, %orp22_3 : f32
          %ip23_0 = arith.addi %pstep_base, %col92 : index
          %vp23_0 = memref.load %x[%ip23_0] : memref<8388608xf32>
          %gtp23_0 = arith.cmpf ogt, %vp23_0, %a23 : f32
          %unp23_0 = arith.cmpf uno, %vp23_0, %vp23_0 : f32
          %orp23_0 = arith.select %gtp23_0, %vp23_0, %a23 : f32
          %np23_0 = arith.select %unp23_0, %vp23_0, %orp23_0 : f32
          %ip23_1 = arith.addi %pstep_base, %col93 : index
          %vp23_1 = memref.load %x[%ip23_1] : memref<8388608xf32>
          %gtp23_1 = arith.cmpf ogt, %vp23_1, %np23_0 : f32
          %unp23_1 = arith.cmpf uno, %vp23_1, %vp23_1 : f32
          %orp23_1 = arith.select %gtp23_1, %vp23_1, %np23_0 : f32
          %np23_1 = arith.select %unp23_1, %vp23_1, %orp23_1 : f32
          %ip23_2 = arith.addi %pstep_base, %col94 : index
          %vp23_2 = memref.load %x[%ip23_2] : memref<8388608xf32>
          %gtp23_2 = arith.cmpf ogt, %vp23_2, %np23_1 : f32
          %unp23_2 = arith.cmpf uno, %vp23_2, %vp23_2 : f32
          %orp23_2 = arith.select %gtp23_2, %vp23_2, %np23_1 : f32
          %np23_2 = arith.select %unp23_2, %vp23_2, %orp23_2 : f32
          %ip23_3 = arith.addi %pstep_base, %col95 : index
          %vp23_3 = memref.load %x[%ip23_3] : memref<8388608xf32>
          %gtp23_3 = arith.cmpf ogt, %vp23_3, %np23_2 : f32
          %unp23_3 = arith.cmpf uno, %vp23_3, %vp23_3 : f32
          %orp23_3 = arith.select %gtp23_3, %vp23_3, %np23_2 : f32
          %np23_3 = arith.select %unp23_3, %vp23_3, %orp23_3 : f32
          %ip24_0 = arith.addi %pstep_base, %col96 : index
          %vp24_0 = memref.load %x[%ip24_0] : memref<8388608xf32>
          %gtp24_0 = arith.cmpf ogt, %vp24_0, %a24 : f32
          %unp24_0 = arith.cmpf uno, %vp24_0, %vp24_0 : f32
          %orp24_0 = arith.select %gtp24_0, %vp24_0, %a24 : f32
          %np24_0 = arith.select %unp24_0, %vp24_0, %orp24_0 : f32
          %ip24_1 = arith.addi %pstep_base, %col97 : index
          %vp24_1 = memref.load %x[%ip24_1] : memref<8388608xf32>
          %gtp24_1 = arith.cmpf ogt, %vp24_1, %np24_0 : f32
          %unp24_1 = arith.cmpf uno, %vp24_1, %vp24_1 : f32
          %orp24_1 = arith.select %gtp24_1, %vp24_1, %np24_0 : f32
          %np24_1 = arith.select %unp24_1, %vp24_1, %orp24_1 : f32
          %ip24_2 = arith.addi %pstep_base, %col98 : index
          %vp24_2 = memref.load %x[%ip24_2] : memref<8388608xf32>
          %gtp24_2 = arith.cmpf ogt, %vp24_2, %np24_1 : f32
          %unp24_2 = arith.cmpf uno, %vp24_2, %vp24_2 : f32
          %orp24_2 = arith.select %gtp24_2, %vp24_2, %np24_1 : f32
          %np24_2 = arith.select %unp24_2, %vp24_2, %orp24_2 : f32
          %ip24_3 = arith.addi %pstep_base, %col99 : index
          %vp24_3 = memref.load %x[%ip24_3] : memref<8388608xf32>
          %gtp24_3 = arith.cmpf ogt, %vp24_3, %np24_2 : f32
          %unp24_3 = arith.cmpf uno, %vp24_3, %vp24_3 : f32
          %orp24_3 = arith.select %gtp24_3, %vp24_3, %np24_2 : f32
          %np24_3 = arith.select %unp24_3, %vp24_3, %orp24_3 : f32
          %ip25_0 = arith.addi %pstep_base, %col100 : index
          %vp25_0 = memref.load %x[%ip25_0] : memref<8388608xf32>
          %gtp25_0 = arith.cmpf ogt, %vp25_0, %a25 : f32
          %unp25_0 = arith.cmpf uno, %vp25_0, %vp25_0 : f32
          %orp25_0 = arith.select %gtp25_0, %vp25_0, %a25 : f32
          %np25_0 = arith.select %unp25_0, %vp25_0, %orp25_0 : f32
          %ip25_1 = arith.addi %pstep_base, %col101 : index
          %vp25_1 = memref.load %x[%ip25_1] : memref<8388608xf32>
          %gtp25_1 = arith.cmpf ogt, %vp25_1, %np25_0 : f32
          %unp25_1 = arith.cmpf uno, %vp25_1, %vp25_1 : f32
          %orp25_1 = arith.select %gtp25_1, %vp25_1, %np25_0 : f32
          %np25_1 = arith.select %unp25_1, %vp25_1, %orp25_1 : f32
          %ip25_2 = arith.addi %pstep_base, %col102 : index
          %vp25_2 = memref.load %x[%ip25_2] : memref<8388608xf32>
          %gtp25_2 = arith.cmpf ogt, %vp25_2, %np25_1 : f32
          %unp25_2 = arith.cmpf uno, %vp25_2, %vp25_2 : f32
          %orp25_2 = arith.select %gtp25_2, %vp25_2, %np25_1 : f32
          %np25_2 = arith.select %unp25_2, %vp25_2, %orp25_2 : f32
          %ip25_3 = arith.addi %pstep_base, %col103 : index
          %vp25_3 = memref.load %x[%ip25_3] : memref<8388608xf32>
          %gtp25_3 = arith.cmpf ogt, %vp25_3, %np25_2 : f32
          %unp25_3 = arith.cmpf uno, %vp25_3, %vp25_3 : f32
          %orp25_3 = arith.select %gtp25_3, %vp25_3, %np25_2 : f32
          %np25_3 = arith.select %unp25_3, %vp25_3, %orp25_3 : f32
          %ip26_0 = arith.addi %pstep_base, %col104 : index
          %vp26_0 = memref.load %x[%ip26_0] : memref<8388608xf32>
          %gtp26_0 = arith.cmpf ogt, %vp26_0, %a26 : f32
          %unp26_0 = arith.cmpf uno, %vp26_0, %vp26_0 : f32
          %orp26_0 = arith.select %gtp26_0, %vp26_0, %a26 : f32
          %np26_0 = arith.select %unp26_0, %vp26_0, %orp26_0 : f32
          %ip26_1 = arith.addi %pstep_base, %col105 : index
          %vp26_1 = memref.load %x[%ip26_1] : memref<8388608xf32>
          %gtp26_1 = arith.cmpf ogt, %vp26_1, %np26_0 : f32
          %unp26_1 = arith.cmpf uno, %vp26_1, %vp26_1 : f32
          %orp26_1 = arith.select %gtp26_1, %vp26_1, %np26_0 : f32
          %np26_1 = arith.select %unp26_1, %vp26_1, %orp26_1 : f32
          %ip26_2 = arith.addi %pstep_base, %col106 : index
          %vp26_2 = memref.load %x[%ip26_2] : memref<8388608xf32>
          %gtp26_2 = arith.cmpf ogt, %vp26_2, %np26_1 : f32
          %unp26_2 = arith.cmpf uno, %vp26_2, %vp26_2 : f32
          %orp26_2 = arith.select %gtp26_2, %vp26_2, %np26_1 : f32
          %np26_2 = arith.select %unp26_2, %vp26_2, %orp26_2 : f32
          %ip26_3 = arith.addi %pstep_base, %col107 : index
          %vp26_3 = memref.load %x[%ip26_3] : memref<8388608xf32>
          %gtp26_3 = arith.cmpf ogt, %vp26_3, %np26_2 : f32
          %unp26_3 = arith.cmpf uno, %vp26_3, %vp26_3 : f32
          %orp26_3 = arith.select %gtp26_3, %vp26_3, %np26_2 : f32
          %np26_3 = arith.select %unp26_3, %vp26_3, %orp26_3 : f32
          %ip27_0 = arith.addi %pstep_base, %col108 : index
          %vp27_0 = memref.load %x[%ip27_0] : memref<8388608xf32>
          %gtp27_0 = arith.cmpf ogt, %vp27_0, %a27 : f32
          %unp27_0 = arith.cmpf uno, %vp27_0, %vp27_0 : f32
          %orp27_0 = arith.select %gtp27_0, %vp27_0, %a27 : f32
          %np27_0 = arith.select %unp27_0, %vp27_0, %orp27_0 : f32
          %ip27_1 = arith.addi %pstep_base, %col109 : index
          %vp27_1 = memref.load %x[%ip27_1] : memref<8388608xf32>
          %gtp27_1 = arith.cmpf ogt, %vp27_1, %np27_0 : f32
          %unp27_1 = arith.cmpf uno, %vp27_1, %vp27_1 : f32
          %orp27_1 = arith.select %gtp27_1, %vp27_1, %np27_0 : f32
          %np27_1 = arith.select %unp27_1, %vp27_1, %orp27_1 : f32
          %ip27_2 = arith.addi %pstep_base, %col110 : index
          %vp27_2 = memref.load %x[%ip27_2] : memref<8388608xf32>
          %gtp27_2 = arith.cmpf ogt, %vp27_2, %np27_1 : f32
          %unp27_2 = arith.cmpf uno, %vp27_2, %vp27_2 : f32
          %orp27_2 = arith.select %gtp27_2, %vp27_2, %np27_1 : f32
          %np27_2 = arith.select %unp27_2, %vp27_2, %orp27_2 : f32
          %ip27_3 = arith.addi %pstep_base, %col111 : index
          %vp27_3 = memref.load %x[%ip27_3] : memref<8388608xf32>
          %gtp27_3 = arith.cmpf ogt, %vp27_3, %np27_2 : f32
          %unp27_3 = arith.cmpf uno, %vp27_3, %vp27_3 : f32
          %orp27_3 = arith.select %gtp27_3, %vp27_3, %np27_2 : f32
          %np27_3 = arith.select %unp27_3, %vp27_3, %orp27_3 : f32
          %ip28_0 = arith.addi %pstep_base, %col112 : index
          %vp28_0 = memref.load %x[%ip28_0] : memref<8388608xf32>
          %gtp28_0 = arith.cmpf ogt, %vp28_0, %a28 : f32
          %unp28_0 = arith.cmpf uno, %vp28_0, %vp28_0 : f32
          %orp28_0 = arith.select %gtp28_0, %vp28_0, %a28 : f32
          %np28_0 = arith.select %unp28_0, %vp28_0, %orp28_0 : f32
          %ip28_1 = arith.addi %pstep_base, %col113 : index
          %vp28_1 = memref.load %x[%ip28_1] : memref<8388608xf32>
          %gtp28_1 = arith.cmpf ogt, %vp28_1, %np28_0 : f32
          %unp28_1 = arith.cmpf uno, %vp28_1, %vp28_1 : f32
          %orp28_1 = arith.select %gtp28_1, %vp28_1, %np28_0 : f32
          %np28_1 = arith.select %unp28_1, %vp28_1, %orp28_1 : f32
          %ip28_2 = arith.addi %pstep_base, %col114 : index
          %vp28_2 = memref.load %x[%ip28_2] : memref<8388608xf32>
          %gtp28_2 = arith.cmpf ogt, %vp28_2, %np28_1 : f32
          %unp28_2 = arith.cmpf uno, %vp28_2, %vp28_2 : f32
          %orp28_2 = arith.select %gtp28_2, %vp28_2, %np28_1 : f32
          %np28_2 = arith.select %unp28_2, %vp28_2, %orp28_2 : f32
          %ip28_3 = arith.addi %pstep_base, %col115 : index
          %vp28_3 = memref.load %x[%ip28_3] : memref<8388608xf32>
          %gtp28_3 = arith.cmpf ogt, %vp28_3, %np28_2 : f32
          %unp28_3 = arith.cmpf uno, %vp28_3, %vp28_3 : f32
          %orp28_3 = arith.select %gtp28_3, %vp28_3, %np28_2 : f32
          %np28_3 = arith.select %unp28_3, %vp28_3, %orp28_3 : f32
          %ip29_0 = arith.addi %pstep_base, %col116 : index
          %vp29_0 = memref.load %x[%ip29_0] : memref<8388608xf32>
          %gtp29_0 = arith.cmpf ogt, %vp29_0, %a29 : f32
          %unp29_0 = arith.cmpf uno, %vp29_0, %vp29_0 : f32
          %orp29_0 = arith.select %gtp29_0, %vp29_0, %a29 : f32
          %np29_0 = arith.select %unp29_0, %vp29_0, %orp29_0 : f32
          %ip29_1 = arith.addi %pstep_base, %col117 : index
          %vp29_1 = memref.load %x[%ip29_1] : memref<8388608xf32>
          %gtp29_1 = arith.cmpf ogt, %vp29_1, %np29_0 : f32
          %unp29_1 = arith.cmpf uno, %vp29_1, %vp29_1 : f32
          %orp29_1 = arith.select %gtp29_1, %vp29_1, %np29_0 : f32
          %np29_1 = arith.select %unp29_1, %vp29_1, %orp29_1 : f32
          %ip29_2 = arith.addi %pstep_base, %col118 : index
          %vp29_2 = memref.load %x[%ip29_2] : memref<8388608xf32>
          %gtp29_2 = arith.cmpf ogt, %vp29_2, %np29_1 : f32
          %unp29_2 = arith.cmpf uno, %vp29_2, %vp29_2 : f32
          %orp29_2 = arith.select %gtp29_2, %vp29_2, %np29_1 : f32
          %np29_2 = arith.select %unp29_2, %vp29_2, %orp29_2 : f32
          %ip29_3 = arith.addi %pstep_base, %col119 : index
          %vp29_3 = memref.load %x[%ip29_3] : memref<8388608xf32>
          %gtp29_3 = arith.cmpf ogt, %vp29_3, %np29_2 : f32
          %unp29_3 = arith.cmpf uno, %vp29_3, %vp29_3 : f32
          %orp29_3 = arith.select %gtp29_3, %vp29_3, %np29_2 : f32
          %np29_3 = arith.select %unp29_3, %vp29_3, %orp29_3 : f32
          %ip30_0 = arith.addi %pstep_base, %col120 : index
          %vp30_0 = memref.load %x[%ip30_0] : memref<8388608xf32>
          %gtp30_0 = arith.cmpf ogt, %vp30_0, %a30 : f32
          %unp30_0 = arith.cmpf uno, %vp30_0, %vp30_0 : f32
          %orp30_0 = arith.select %gtp30_0, %vp30_0, %a30 : f32
          %np30_0 = arith.select %unp30_0, %vp30_0, %orp30_0 : f32
          %ip30_1 = arith.addi %pstep_base, %col121 : index
          %vp30_1 = memref.load %x[%ip30_1] : memref<8388608xf32>
          %gtp30_1 = arith.cmpf ogt, %vp30_1, %np30_0 : f32
          %unp30_1 = arith.cmpf uno, %vp30_1, %vp30_1 : f32
          %orp30_1 = arith.select %gtp30_1, %vp30_1, %np30_0 : f32
          %np30_1 = arith.select %unp30_1, %vp30_1, %orp30_1 : f32
          %ip30_2 = arith.addi %pstep_base, %col122 : index
          %vp30_2 = memref.load %x[%ip30_2] : memref<8388608xf32>
          %gtp30_2 = arith.cmpf ogt, %vp30_2, %np30_1 : f32
          %unp30_2 = arith.cmpf uno, %vp30_2, %vp30_2 : f32
          %orp30_2 = arith.select %gtp30_2, %vp30_2, %np30_1 : f32
          %np30_2 = arith.select %unp30_2, %vp30_2, %orp30_2 : f32
          %ip30_3 = arith.addi %pstep_base, %col123 : index
          %vp30_3 = memref.load %x[%ip30_3] : memref<8388608xf32>
          %gtp30_3 = arith.cmpf ogt, %vp30_3, %np30_2 : f32
          %unp30_3 = arith.cmpf uno, %vp30_3, %vp30_3 : f32
          %orp30_3 = arith.select %gtp30_3, %vp30_3, %np30_2 : f32
          %np30_3 = arith.select %unp30_3, %vp30_3, %orp30_3 : f32
          %ip31_0 = arith.addi %pstep_base, %col124 : index
          %vp31_0 = memref.load %x[%ip31_0] : memref<8388608xf32>
          %gtp31_0 = arith.cmpf ogt, %vp31_0, %a31 : f32
          %unp31_0 = arith.cmpf uno, %vp31_0, %vp31_0 : f32
          %orp31_0 = arith.select %gtp31_0, %vp31_0, %a31 : f32
          %np31_0 = arith.select %unp31_0, %vp31_0, %orp31_0 : f32
          %ip31_1 = arith.addi %pstep_base, %col125 : index
          %vp31_1 = memref.load %x[%ip31_1] : memref<8388608xf32>
          %gtp31_1 = arith.cmpf ogt, %vp31_1, %np31_0 : f32
          %unp31_1 = arith.cmpf uno, %vp31_1, %vp31_1 : f32
          %orp31_1 = arith.select %gtp31_1, %vp31_1, %np31_0 : f32
          %np31_1 = arith.select %unp31_1, %vp31_1, %orp31_1 : f32
          %ip31_2 = arith.addi %pstep_base, %col126 : index
          %vp31_2 = memref.load %x[%ip31_2] : memref<8388608xf32>
          %gtp31_2 = arith.cmpf ogt, %vp31_2, %np31_1 : f32
          %unp31_2 = arith.cmpf uno, %vp31_2, %vp31_2 : f32
          %orp31_2 = arith.select %gtp31_2, %vp31_2, %np31_1 : f32
          %np31_2 = arith.select %unp31_2, %vp31_2, %orp31_2 : f32
          %ip31_3 = arith.addi %pstep_base, %col127 : index
          %vp31_3 = memref.load %x[%ip31_3] : memref<8388608xf32>
          %gtp31_3 = arith.cmpf ogt, %vp31_3, %np31_2 : f32
          %unp31_3 = arith.cmpf uno, %vp31_3, %vp31_3 : f32
          %orp31_3 = arith.select %gtp31_3, %vp31_3, %np31_2 : f32
          %np31_3 = arith.select %unp31_3, %vp31_3, %orp31_3 : f32
          scf.yield %np0_3, %np1_3, %np2_3, %np3_3, %np4_3, %np5_3, %np6_3, %np7_3, %np8_3, %np9_3, %np10_3, %np11_3, %np12_3, %np13_3, %np14_3, %np15_3, %np16_3, %np17_3, %np18_3, %np19_3, %np20_3, %np21_3, %np22_3, %np23_3, %np24_3, %np25_3, %np26_3, %np27_3, %np28_3, %np29_3, %np30_3, %np31_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m16, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m16, %m16 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m16, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m16, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m17, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m17, %m17 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m17, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m17, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m18, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m18, %m18 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m18, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m18, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m19, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m19, %m19 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m19, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m19, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m20, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m20, %m20 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m20, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m20, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m21, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m21, %m21 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m21, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m21, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m22, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m22, %m22 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m22, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m22, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m23, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m23, %m23 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m23, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m23, %ormt0_7 : f32
        %gtmt0_8 = arith.cmpf ogt, %m24, %m8 : f32
        %unmt0_8 = arith.cmpf uno, %m24, %m24 : f32
        %ormt0_8 = arith.select %gtmt0_8, %m24, %m8 : f32
        %mt0_8 = arith.select %unmt0_8, %m24, %ormt0_8 : f32
        %gtmt0_9 = arith.cmpf ogt, %m25, %m9 : f32
        %unmt0_9 = arith.cmpf uno, %m25, %m25 : f32
        %ormt0_9 = arith.select %gtmt0_9, %m25, %m9 : f32
        %mt0_9 = arith.select %unmt0_9, %m25, %ormt0_9 : f32
        %gtmt0_10 = arith.cmpf ogt, %m26, %m10 : f32
        %unmt0_10 = arith.cmpf uno, %m26, %m26 : f32
        %ormt0_10 = arith.select %gtmt0_10, %m26, %m10 : f32
        %mt0_10 = arith.select %unmt0_10, %m26, %ormt0_10 : f32
        %gtmt0_11 = arith.cmpf ogt, %m27, %m11 : f32
        %unmt0_11 = arith.cmpf uno, %m27, %m27 : f32
        %ormt0_11 = arith.select %gtmt0_11, %m27, %m11 : f32
        %mt0_11 = arith.select %unmt0_11, %m27, %ormt0_11 : f32
        %gtmt0_12 = arith.cmpf ogt, %m28, %m12 : f32
        %unmt0_12 = arith.cmpf uno, %m28, %m28 : f32
        %ormt0_12 = arith.select %gtmt0_12, %m28, %m12 : f32
        %mt0_12 = arith.select %unmt0_12, %m28, %ormt0_12 : f32
        %gtmt0_13 = arith.cmpf ogt, %m29, %m13 : f32
        %unmt0_13 = arith.cmpf uno, %m29, %m29 : f32
        %ormt0_13 = arith.select %gtmt0_13, %m29, %m13 : f32
        %mt0_13 = arith.select %unmt0_13, %m29, %ormt0_13 : f32
        %gtmt0_14 = arith.cmpf ogt, %m30, %m14 : f32
        %unmt0_14 = arith.cmpf uno, %m30, %m30 : f32
        %ormt0_14 = arith.select %gtmt0_14, %m30, %m14 : f32
        %mt0_14 = arith.select %unmt0_14, %m30, %ormt0_14 : f32
        %gtmt0_15 = arith.cmpf ogt, %m31, %m15 : f32
        %unmt0_15 = arith.cmpf uno, %m31, %m31 : f32
        %ormt0_15 = arith.select %gtmt0_15, %m31, %m15 : f32
        %mt0_15 = arith.select %unmt0_15, %m31, %ormt0_15 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_8, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_8, %mt0_8 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_8, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_8, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_9, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_9, %mt0_9 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_9, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_9, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_10, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_10, %mt0_10 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_10, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_10, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_11, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_11, %mt0_11 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_11, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_11, %ormt1_3 : f32
        %gtmt1_4 = arith.cmpf ogt, %mt0_12, %mt0_4 : f32
        %unmt1_4 = arith.cmpf uno, %mt0_12, %mt0_12 : f32
        %ormt1_4 = arith.select %gtmt1_4, %mt0_12, %mt0_4 : f32
        %mt1_4 = arith.select %unmt1_4, %mt0_12, %ormt1_4 : f32
        %gtmt1_5 = arith.cmpf ogt, %mt0_13, %mt0_5 : f32
        %unmt1_5 = arith.cmpf uno, %mt0_13, %mt0_13 : f32
        %ormt1_5 = arith.select %gtmt1_5, %mt0_13, %mt0_5 : f32
        %mt1_5 = arith.select %unmt1_5, %mt0_13, %ormt1_5 : f32
        %gtmt1_6 = arith.cmpf ogt, %mt0_14, %mt0_6 : f32
        %unmt1_6 = arith.cmpf uno, %mt0_14, %mt0_14 : f32
        %ormt1_6 = arith.select %gtmt1_6, %mt0_14, %mt0_6 : f32
        %mt1_6 = arith.select %unmt1_6, %mt0_14, %ormt1_6 : f32
        %gtmt1_7 = arith.cmpf ogt, %mt0_15, %mt0_7 : f32
        %unmt1_7 = arith.cmpf uno, %mt0_15, %mt0_15 : f32
        %ormt1_7 = arith.select %gtmt1_7, %mt0_15, %mt0_7 : f32
        %mt1_7 = arith.select %unmt1_7, %mt0_15, %ormt1_7 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_4, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_4, %mt1_4 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_4, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_4, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_5, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_5, %mt1_5 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_5, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_5, %ormt2_1 : f32
        %gtmt2_2 = arith.cmpf ogt, %mt1_6, %mt1_2 : f32
        %unmt2_2 = arith.cmpf uno, %mt1_6, %mt1_6 : f32
        %ormt2_2 = arith.select %gtmt2_2, %mt1_6, %mt1_2 : f32
        %mt2_2 = arith.select %unmt2_2, %mt1_6, %ormt2_2 : f32
        %gtmt2_3 = arith.cmpf ogt, %mt1_7, %mt1_3 : f32
        %unmt2_3 = arith.cmpf uno, %mt1_7, %mt1_7 : f32
        %ormt2_3 = arith.select %gtmt2_3, %mt1_7, %mt1_3 : f32
        %mt2_3 = arith.select %unmt2_3, %mt1_7, %ormt2_3 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_2, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_2, %mt2_2 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_2, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_2, %ormt3_0 : f32
        %gtmt3_1 = arith.cmpf ogt, %mt2_3, %mt2_1 : f32
        %unmt3_1 = arith.cmpf uno, %mt2_3, %mt2_3 : f32
        %ormt3_1 = arith.select %gtmt3_1, %mt2_3, %mt2_1 : f32
        %mt3_1 = arith.select %unmt3_1, %mt2_3, %ormt3_1 : f32
        %gtmt4_0 = arith.cmpf ogt, %mt3_1, %mt3_0 : f32
        %unmt4_0 = arith.cmpf uno, %mt3_1, %mt3_1 : f32
        %ormt4_0 = arith.select %gtmt4_0, %mt3_1, %mt3_0 : f32
        %mt4_0 = arith.select %unmt4_0, %mt3_1, %ormt4_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15, %s16, %s17, %s18, %s19, %s20, %s21, %s22, %s23, %s24, %s25, %s26, %s27, %s28, %s29, %s30, %s31 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero, %b16 = %positive_zero, %b17 = %positive_zero, %b18 = %positive_zero, %b19 = %positive_zero, %b20 = %positive_zero, %b21 = %positive_zero, %b22 = %positive_zero, %b23 = %positive_zero, %b24 = %positive_zero, %b25 = %positive_zero, %b26 = %positive_zero, %b27 = %positive_zero, %b28 = %positive_zero, %b29 = %positive_zero, %b30 = %positive_zero, %b31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<8388608xf32>
          %dq0_0 = arith.subf %vq0_0, %mt4_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<8388608xf32>
          %dq0_1 = arith.subf %vq0_1, %mt4_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq0_2 = arith.addi %qstep_base, %col2 : index
          %vq0_2 = memref.load %x[%iq0_2] : memref<8388608xf32>
          %dq0_2 = arith.subf %vq0_2, %mt4_0 : f32
          %eq0_2 = math.exp %dq0_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_2 = arith.addf %nq0_1, %eq0_2 : f32
          %iq0_3 = arith.addi %qstep_base, %col3 : index
          %vq0_3 = memref.load %x[%iq0_3] : memref<8388608xf32>
          %dq0_3 = arith.subf %vq0_3, %mt4_0 : f32
          %eq0_3 = math.exp %dq0_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_3 = arith.addf %nq0_2, %eq0_3 : f32
          %iq1_0 = arith.addi %qstep_base, %col4 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<8388608xf32>
          %dq1_0 = arith.subf %vq1_0, %mt4_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col5 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<8388608xf32>
          %dq1_1 = arith.subf %vq1_1, %mt4_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq1_2 = arith.addi %qstep_base, %col6 : index
          %vq1_2 = memref.load %x[%iq1_2] : memref<8388608xf32>
          %dq1_2 = arith.subf %vq1_2, %mt4_0 : f32
          %eq1_2 = math.exp %dq1_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_2 = arith.addf %nq1_1, %eq1_2 : f32
          %iq1_3 = arith.addi %qstep_base, %col7 : index
          %vq1_3 = memref.load %x[%iq1_3] : memref<8388608xf32>
          %dq1_3 = arith.subf %vq1_3, %mt4_0 : f32
          %eq1_3 = math.exp %dq1_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_3 = arith.addf %nq1_2, %eq1_3 : f32
          %iq2_0 = arith.addi %qstep_base, %col8 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<8388608xf32>
          %dq2_0 = arith.subf %vq2_0, %mt4_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col9 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<8388608xf32>
          %dq2_1 = arith.subf %vq2_1, %mt4_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq2_2 = arith.addi %qstep_base, %col10 : index
          %vq2_2 = memref.load %x[%iq2_2] : memref<8388608xf32>
          %dq2_2 = arith.subf %vq2_2, %mt4_0 : f32
          %eq2_2 = math.exp %dq2_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_2 = arith.addf %nq2_1, %eq2_2 : f32
          %iq2_3 = arith.addi %qstep_base, %col11 : index
          %vq2_3 = memref.load %x[%iq2_3] : memref<8388608xf32>
          %dq2_3 = arith.subf %vq2_3, %mt4_0 : f32
          %eq2_3 = math.exp %dq2_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_3 = arith.addf %nq2_2, %eq2_3 : f32
          %iq3_0 = arith.addi %qstep_base, %col12 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<8388608xf32>
          %dq3_0 = arith.subf %vq3_0, %mt4_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col13 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<8388608xf32>
          %dq3_1 = arith.subf %vq3_1, %mt4_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq3_2 = arith.addi %qstep_base, %col14 : index
          %vq3_2 = memref.load %x[%iq3_2] : memref<8388608xf32>
          %dq3_2 = arith.subf %vq3_2, %mt4_0 : f32
          %eq3_2 = math.exp %dq3_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_2 = arith.addf %nq3_1, %eq3_2 : f32
          %iq3_3 = arith.addi %qstep_base, %col15 : index
          %vq3_3 = memref.load %x[%iq3_3] : memref<8388608xf32>
          %dq3_3 = arith.subf %vq3_3, %mt4_0 : f32
          %eq3_3 = math.exp %dq3_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_3 = arith.addf %nq3_2, %eq3_3 : f32
          %iq4_0 = arith.addi %qstep_base, %col16 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<8388608xf32>
          %dq4_0 = arith.subf %vq4_0, %mt4_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col17 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<8388608xf32>
          %dq4_1 = arith.subf %vq4_1, %mt4_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq4_2 = arith.addi %qstep_base, %col18 : index
          %vq4_2 = memref.load %x[%iq4_2] : memref<8388608xf32>
          %dq4_2 = arith.subf %vq4_2, %mt4_0 : f32
          %eq4_2 = math.exp %dq4_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_2 = arith.addf %nq4_1, %eq4_2 : f32
          %iq4_3 = arith.addi %qstep_base, %col19 : index
          %vq4_3 = memref.load %x[%iq4_3] : memref<8388608xf32>
          %dq4_3 = arith.subf %vq4_3, %mt4_0 : f32
          %eq4_3 = math.exp %dq4_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_3 = arith.addf %nq4_2, %eq4_3 : f32
          %iq5_0 = arith.addi %qstep_base, %col20 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<8388608xf32>
          %dq5_0 = arith.subf %vq5_0, %mt4_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col21 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<8388608xf32>
          %dq5_1 = arith.subf %vq5_1, %mt4_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq5_2 = arith.addi %qstep_base, %col22 : index
          %vq5_2 = memref.load %x[%iq5_2] : memref<8388608xf32>
          %dq5_2 = arith.subf %vq5_2, %mt4_0 : f32
          %eq5_2 = math.exp %dq5_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_2 = arith.addf %nq5_1, %eq5_2 : f32
          %iq5_3 = arith.addi %qstep_base, %col23 : index
          %vq5_3 = memref.load %x[%iq5_3] : memref<8388608xf32>
          %dq5_3 = arith.subf %vq5_3, %mt4_0 : f32
          %eq5_3 = math.exp %dq5_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_3 = arith.addf %nq5_2, %eq5_3 : f32
          %iq6_0 = arith.addi %qstep_base, %col24 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<8388608xf32>
          %dq6_0 = arith.subf %vq6_0, %mt4_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col25 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<8388608xf32>
          %dq6_1 = arith.subf %vq6_1, %mt4_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq6_2 = arith.addi %qstep_base, %col26 : index
          %vq6_2 = memref.load %x[%iq6_2] : memref<8388608xf32>
          %dq6_2 = arith.subf %vq6_2, %mt4_0 : f32
          %eq6_2 = math.exp %dq6_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_2 = arith.addf %nq6_1, %eq6_2 : f32
          %iq6_3 = arith.addi %qstep_base, %col27 : index
          %vq6_3 = memref.load %x[%iq6_3] : memref<8388608xf32>
          %dq6_3 = arith.subf %vq6_3, %mt4_0 : f32
          %eq6_3 = math.exp %dq6_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_3 = arith.addf %nq6_2, %eq6_3 : f32
          %iq7_0 = arith.addi %qstep_base, %col28 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<8388608xf32>
          %dq7_0 = arith.subf %vq7_0, %mt4_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col29 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<8388608xf32>
          %dq7_1 = arith.subf %vq7_1, %mt4_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq7_2 = arith.addi %qstep_base, %col30 : index
          %vq7_2 = memref.load %x[%iq7_2] : memref<8388608xf32>
          %dq7_2 = arith.subf %vq7_2, %mt4_0 : f32
          %eq7_2 = math.exp %dq7_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_2 = arith.addf %nq7_1, %eq7_2 : f32
          %iq7_3 = arith.addi %qstep_base, %col31 : index
          %vq7_3 = memref.load %x[%iq7_3] : memref<8388608xf32>
          %dq7_3 = arith.subf %vq7_3, %mt4_0 : f32
          %eq7_3 = math.exp %dq7_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_3 = arith.addf %nq7_2, %eq7_3 : f32
          %iq8_0 = arith.addi %qstep_base, %col32 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<8388608xf32>
          %dq8_0 = arith.subf %vq8_0, %mt4_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq8_1 = arith.addi %qstep_base, %col33 : index
          %vq8_1 = memref.load %x[%iq8_1] : memref<8388608xf32>
          %dq8_1 = arith.subf %vq8_1, %mt4_0 : f32
          %eq8_1 = math.exp %dq8_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_1 = arith.addf %nq8_0, %eq8_1 : f32
          %iq8_2 = arith.addi %qstep_base, %col34 : index
          %vq8_2 = memref.load %x[%iq8_2] : memref<8388608xf32>
          %dq8_2 = arith.subf %vq8_2, %mt4_0 : f32
          %eq8_2 = math.exp %dq8_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_2 = arith.addf %nq8_1, %eq8_2 : f32
          %iq8_3 = arith.addi %qstep_base, %col35 : index
          %vq8_3 = memref.load %x[%iq8_3] : memref<8388608xf32>
          %dq8_3 = arith.subf %vq8_3, %mt4_0 : f32
          %eq8_3 = math.exp %dq8_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_3 = arith.addf %nq8_2, %eq8_3 : f32
          %iq9_0 = arith.addi %qstep_base, %col36 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<8388608xf32>
          %dq9_0 = arith.subf %vq9_0, %mt4_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq9_1 = arith.addi %qstep_base, %col37 : index
          %vq9_1 = memref.load %x[%iq9_1] : memref<8388608xf32>
          %dq9_1 = arith.subf %vq9_1, %mt4_0 : f32
          %eq9_1 = math.exp %dq9_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_1 = arith.addf %nq9_0, %eq9_1 : f32
          %iq9_2 = arith.addi %qstep_base, %col38 : index
          %vq9_2 = memref.load %x[%iq9_2] : memref<8388608xf32>
          %dq9_2 = arith.subf %vq9_2, %mt4_0 : f32
          %eq9_2 = math.exp %dq9_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_2 = arith.addf %nq9_1, %eq9_2 : f32
          %iq9_3 = arith.addi %qstep_base, %col39 : index
          %vq9_3 = memref.load %x[%iq9_3] : memref<8388608xf32>
          %dq9_3 = arith.subf %vq9_3, %mt4_0 : f32
          %eq9_3 = math.exp %dq9_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_3 = arith.addf %nq9_2, %eq9_3 : f32
          %iq10_0 = arith.addi %qstep_base, %col40 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<8388608xf32>
          %dq10_0 = arith.subf %vq10_0, %mt4_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq10_1 = arith.addi %qstep_base, %col41 : index
          %vq10_1 = memref.load %x[%iq10_1] : memref<8388608xf32>
          %dq10_1 = arith.subf %vq10_1, %mt4_0 : f32
          %eq10_1 = math.exp %dq10_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_1 = arith.addf %nq10_0, %eq10_1 : f32
          %iq10_2 = arith.addi %qstep_base, %col42 : index
          %vq10_2 = memref.load %x[%iq10_2] : memref<8388608xf32>
          %dq10_2 = arith.subf %vq10_2, %mt4_0 : f32
          %eq10_2 = math.exp %dq10_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_2 = arith.addf %nq10_1, %eq10_2 : f32
          %iq10_3 = arith.addi %qstep_base, %col43 : index
          %vq10_3 = memref.load %x[%iq10_3] : memref<8388608xf32>
          %dq10_3 = arith.subf %vq10_3, %mt4_0 : f32
          %eq10_3 = math.exp %dq10_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_3 = arith.addf %nq10_2, %eq10_3 : f32
          %iq11_0 = arith.addi %qstep_base, %col44 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<8388608xf32>
          %dq11_0 = arith.subf %vq11_0, %mt4_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq11_1 = arith.addi %qstep_base, %col45 : index
          %vq11_1 = memref.load %x[%iq11_1] : memref<8388608xf32>
          %dq11_1 = arith.subf %vq11_1, %mt4_0 : f32
          %eq11_1 = math.exp %dq11_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_1 = arith.addf %nq11_0, %eq11_1 : f32
          %iq11_2 = arith.addi %qstep_base, %col46 : index
          %vq11_2 = memref.load %x[%iq11_2] : memref<8388608xf32>
          %dq11_2 = arith.subf %vq11_2, %mt4_0 : f32
          %eq11_2 = math.exp %dq11_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_2 = arith.addf %nq11_1, %eq11_2 : f32
          %iq11_3 = arith.addi %qstep_base, %col47 : index
          %vq11_3 = memref.load %x[%iq11_3] : memref<8388608xf32>
          %dq11_3 = arith.subf %vq11_3, %mt4_0 : f32
          %eq11_3 = math.exp %dq11_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_3 = arith.addf %nq11_2, %eq11_3 : f32
          %iq12_0 = arith.addi %qstep_base, %col48 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<8388608xf32>
          %dq12_0 = arith.subf %vq12_0, %mt4_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq12_1 = arith.addi %qstep_base, %col49 : index
          %vq12_1 = memref.load %x[%iq12_1] : memref<8388608xf32>
          %dq12_1 = arith.subf %vq12_1, %mt4_0 : f32
          %eq12_1 = math.exp %dq12_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_1 = arith.addf %nq12_0, %eq12_1 : f32
          %iq12_2 = arith.addi %qstep_base, %col50 : index
          %vq12_2 = memref.load %x[%iq12_2] : memref<8388608xf32>
          %dq12_2 = arith.subf %vq12_2, %mt4_0 : f32
          %eq12_2 = math.exp %dq12_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_2 = arith.addf %nq12_1, %eq12_2 : f32
          %iq12_3 = arith.addi %qstep_base, %col51 : index
          %vq12_3 = memref.load %x[%iq12_3] : memref<8388608xf32>
          %dq12_3 = arith.subf %vq12_3, %mt4_0 : f32
          %eq12_3 = math.exp %dq12_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_3 = arith.addf %nq12_2, %eq12_3 : f32
          %iq13_0 = arith.addi %qstep_base, %col52 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<8388608xf32>
          %dq13_0 = arith.subf %vq13_0, %mt4_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq13_1 = arith.addi %qstep_base, %col53 : index
          %vq13_1 = memref.load %x[%iq13_1] : memref<8388608xf32>
          %dq13_1 = arith.subf %vq13_1, %mt4_0 : f32
          %eq13_1 = math.exp %dq13_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_1 = arith.addf %nq13_0, %eq13_1 : f32
          %iq13_2 = arith.addi %qstep_base, %col54 : index
          %vq13_2 = memref.load %x[%iq13_2] : memref<8388608xf32>
          %dq13_2 = arith.subf %vq13_2, %mt4_0 : f32
          %eq13_2 = math.exp %dq13_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_2 = arith.addf %nq13_1, %eq13_2 : f32
          %iq13_3 = arith.addi %qstep_base, %col55 : index
          %vq13_3 = memref.load %x[%iq13_3] : memref<8388608xf32>
          %dq13_3 = arith.subf %vq13_3, %mt4_0 : f32
          %eq13_3 = math.exp %dq13_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_3 = arith.addf %nq13_2, %eq13_3 : f32
          %iq14_0 = arith.addi %qstep_base, %col56 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<8388608xf32>
          %dq14_0 = arith.subf %vq14_0, %mt4_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq14_1 = arith.addi %qstep_base, %col57 : index
          %vq14_1 = memref.load %x[%iq14_1] : memref<8388608xf32>
          %dq14_1 = arith.subf %vq14_1, %mt4_0 : f32
          %eq14_1 = math.exp %dq14_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_1 = arith.addf %nq14_0, %eq14_1 : f32
          %iq14_2 = arith.addi %qstep_base, %col58 : index
          %vq14_2 = memref.load %x[%iq14_2] : memref<8388608xf32>
          %dq14_2 = arith.subf %vq14_2, %mt4_0 : f32
          %eq14_2 = math.exp %dq14_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_2 = arith.addf %nq14_1, %eq14_2 : f32
          %iq14_3 = arith.addi %qstep_base, %col59 : index
          %vq14_3 = memref.load %x[%iq14_3] : memref<8388608xf32>
          %dq14_3 = arith.subf %vq14_3, %mt4_0 : f32
          %eq14_3 = math.exp %dq14_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_3 = arith.addf %nq14_2, %eq14_3 : f32
          %iq15_0 = arith.addi %qstep_base, %col60 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<8388608xf32>
          %dq15_0 = arith.subf %vq15_0, %mt4_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq15_1 = arith.addi %qstep_base, %col61 : index
          %vq15_1 = memref.load %x[%iq15_1] : memref<8388608xf32>
          %dq15_1 = arith.subf %vq15_1, %mt4_0 : f32
          %eq15_1 = math.exp %dq15_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_1 = arith.addf %nq15_0, %eq15_1 : f32
          %iq15_2 = arith.addi %qstep_base, %col62 : index
          %vq15_2 = memref.load %x[%iq15_2] : memref<8388608xf32>
          %dq15_2 = arith.subf %vq15_2, %mt4_0 : f32
          %eq15_2 = math.exp %dq15_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_2 = arith.addf %nq15_1, %eq15_2 : f32
          %iq15_3 = arith.addi %qstep_base, %col63 : index
          %vq15_3 = memref.load %x[%iq15_3] : memref<8388608xf32>
          %dq15_3 = arith.subf %vq15_3, %mt4_0 : f32
          %eq15_3 = math.exp %dq15_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_3 = arith.addf %nq15_2, %eq15_3 : f32
          %iq16_0 = arith.addi %qstep_base, %col64 : index
          %vq16_0 = memref.load %x[%iq16_0] : memref<8388608xf32>
          %dq16_0 = arith.subf %vq16_0, %mt4_0 : f32
          %eq16_0 = math.exp %dq16_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_0 = arith.addf %b16, %eq16_0 : f32
          %iq16_1 = arith.addi %qstep_base, %col65 : index
          %vq16_1 = memref.load %x[%iq16_1] : memref<8388608xf32>
          %dq16_1 = arith.subf %vq16_1, %mt4_0 : f32
          %eq16_1 = math.exp %dq16_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_1 = arith.addf %nq16_0, %eq16_1 : f32
          %iq16_2 = arith.addi %qstep_base, %col66 : index
          %vq16_2 = memref.load %x[%iq16_2] : memref<8388608xf32>
          %dq16_2 = arith.subf %vq16_2, %mt4_0 : f32
          %eq16_2 = math.exp %dq16_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_2 = arith.addf %nq16_1, %eq16_2 : f32
          %iq16_3 = arith.addi %qstep_base, %col67 : index
          %vq16_3 = memref.load %x[%iq16_3] : memref<8388608xf32>
          %dq16_3 = arith.subf %vq16_3, %mt4_0 : f32
          %eq16_3 = math.exp %dq16_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_3 = arith.addf %nq16_2, %eq16_3 : f32
          %iq17_0 = arith.addi %qstep_base, %col68 : index
          %vq17_0 = memref.load %x[%iq17_0] : memref<8388608xf32>
          %dq17_0 = arith.subf %vq17_0, %mt4_0 : f32
          %eq17_0 = math.exp %dq17_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_0 = arith.addf %b17, %eq17_0 : f32
          %iq17_1 = arith.addi %qstep_base, %col69 : index
          %vq17_1 = memref.load %x[%iq17_1] : memref<8388608xf32>
          %dq17_1 = arith.subf %vq17_1, %mt4_0 : f32
          %eq17_1 = math.exp %dq17_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_1 = arith.addf %nq17_0, %eq17_1 : f32
          %iq17_2 = arith.addi %qstep_base, %col70 : index
          %vq17_2 = memref.load %x[%iq17_2] : memref<8388608xf32>
          %dq17_2 = arith.subf %vq17_2, %mt4_0 : f32
          %eq17_2 = math.exp %dq17_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_2 = arith.addf %nq17_1, %eq17_2 : f32
          %iq17_3 = arith.addi %qstep_base, %col71 : index
          %vq17_3 = memref.load %x[%iq17_3] : memref<8388608xf32>
          %dq17_3 = arith.subf %vq17_3, %mt4_0 : f32
          %eq17_3 = math.exp %dq17_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_3 = arith.addf %nq17_2, %eq17_3 : f32
          %iq18_0 = arith.addi %qstep_base, %col72 : index
          %vq18_0 = memref.load %x[%iq18_0] : memref<8388608xf32>
          %dq18_0 = arith.subf %vq18_0, %mt4_0 : f32
          %eq18_0 = math.exp %dq18_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_0 = arith.addf %b18, %eq18_0 : f32
          %iq18_1 = arith.addi %qstep_base, %col73 : index
          %vq18_1 = memref.load %x[%iq18_1] : memref<8388608xf32>
          %dq18_1 = arith.subf %vq18_1, %mt4_0 : f32
          %eq18_1 = math.exp %dq18_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_1 = arith.addf %nq18_0, %eq18_1 : f32
          %iq18_2 = arith.addi %qstep_base, %col74 : index
          %vq18_2 = memref.load %x[%iq18_2] : memref<8388608xf32>
          %dq18_2 = arith.subf %vq18_2, %mt4_0 : f32
          %eq18_2 = math.exp %dq18_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_2 = arith.addf %nq18_1, %eq18_2 : f32
          %iq18_3 = arith.addi %qstep_base, %col75 : index
          %vq18_3 = memref.load %x[%iq18_3] : memref<8388608xf32>
          %dq18_3 = arith.subf %vq18_3, %mt4_0 : f32
          %eq18_3 = math.exp %dq18_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_3 = arith.addf %nq18_2, %eq18_3 : f32
          %iq19_0 = arith.addi %qstep_base, %col76 : index
          %vq19_0 = memref.load %x[%iq19_0] : memref<8388608xf32>
          %dq19_0 = arith.subf %vq19_0, %mt4_0 : f32
          %eq19_0 = math.exp %dq19_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_0 = arith.addf %b19, %eq19_0 : f32
          %iq19_1 = arith.addi %qstep_base, %col77 : index
          %vq19_1 = memref.load %x[%iq19_1] : memref<8388608xf32>
          %dq19_1 = arith.subf %vq19_1, %mt4_0 : f32
          %eq19_1 = math.exp %dq19_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_1 = arith.addf %nq19_0, %eq19_1 : f32
          %iq19_2 = arith.addi %qstep_base, %col78 : index
          %vq19_2 = memref.load %x[%iq19_2] : memref<8388608xf32>
          %dq19_2 = arith.subf %vq19_2, %mt4_0 : f32
          %eq19_2 = math.exp %dq19_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_2 = arith.addf %nq19_1, %eq19_2 : f32
          %iq19_3 = arith.addi %qstep_base, %col79 : index
          %vq19_3 = memref.load %x[%iq19_3] : memref<8388608xf32>
          %dq19_3 = arith.subf %vq19_3, %mt4_0 : f32
          %eq19_3 = math.exp %dq19_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_3 = arith.addf %nq19_2, %eq19_3 : f32
          %iq20_0 = arith.addi %qstep_base, %col80 : index
          %vq20_0 = memref.load %x[%iq20_0] : memref<8388608xf32>
          %dq20_0 = arith.subf %vq20_0, %mt4_0 : f32
          %eq20_0 = math.exp %dq20_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_0 = arith.addf %b20, %eq20_0 : f32
          %iq20_1 = arith.addi %qstep_base, %col81 : index
          %vq20_1 = memref.load %x[%iq20_1] : memref<8388608xf32>
          %dq20_1 = arith.subf %vq20_1, %mt4_0 : f32
          %eq20_1 = math.exp %dq20_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_1 = arith.addf %nq20_0, %eq20_1 : f32
          %iq20_2 = arith.addi %qstep_base, %col82 : index
          %vq20_2 = memref.load %x[%iq20_2] : memref<8388608xf32>
          %dq20_2 = arith.subf %vq20_2, %mt4_0 : f32
          %eq20_2 = math.exp %dq20_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_2 = arith.addf %nq20_1, %eq20_2 : f32
          %iq20_3 = arith.addi %qstep_base, %col83 : index
          %vq20_3 = memref.load %x[%iq20_3] : memref<8388608xf32>
          %dq20_3 = arith.subf %vq20_3, %mt4_0 : f32
          %eq20_3 = math.exp %dq20_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_3 = arith.addf %nq20_2, %eq20_3 : f32
          %iq21_0 = arith.addi %qstep_base, %col84 : index
          %vq21_0 = memref.load %x[%iq21_0] : memref<8388608xf32>
          %dq21_0 = arith.subf %vq21_0, %mt4_0 : f32
          %eq21_0 = math.exp %dq21_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_0 = arith.addf %b21, %eq21_0 : f32
          %iq21_1 = arith.addi %qstep_base, %col85 : index
          %vq21_1 = memref.load %x[%iq21_1] : memref<8388608xf32>
          %dq21_1 = arith.subf %vq21_1, %mt4_0 : f32
          %eq21_1 = math.exp %dq21_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_1 = arith.addf %nq21_0, %eq21_1 : f32
          %iq21_2 = arith.addi %qstep_base, %col86 : index
          %vq21_2 = memref.load %x[%iq21_2] : memref<8388608xf32>
          %dq21_2 = arith.subf %vq21_2, %mt4_0 : f32
          %eq21_2 = math.exp %dq21_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_2 = arith.addf %nq21_1, %eq21_2 : f32
          %iq21_3 = arith.addi %qstep_base, %col87 : index
          %vq21_3 = memref.load %x[%iq21_3] : memref<8388608xf32>
          %dq21_3 = arith.subf %vq21_3, %mt4_0 : f32
          %eq21_3 = math.exp %dq21_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_3 = arith.addf %nq21_2, %eq21_3 : f32
          %iq22_0 = arith.addi %qstep_base, %col88 : index
          %vq22_0 = memref.load %x[%iq22_0] : memref<8388608xf32>
          %dq22_0 = arith.subf %vq22_0, %mt4_0 : f32
          %eq22_0 = math.exp %dq22_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_0 = arith.addf %b22, %eq22_0 : f32
          %iq22_1 = arith.addi %qstep_base, %col89 : index
          %vq22_1 = memref.load %x[%iq22_1] : memref<8388608xf32>
          %dq22_1 = arith.subf %vq22_1, %mt4_0 : f32
          %eq22_1 = math.exp %dq22_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_1 = arith.addf %nq22_0, %eq22_1 : f32
          %iq22_2 = arith.addi %qstep_base, %col90 : index
          %vq22_2 = memref.load %x[%iq22_2] : memref<8388608xf32>
          %dq22_2 = arith.subf %vq22_2, %mt4_0 : f32
          %eq22_2 = math.exp %dq22_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_2 = arith.addf %nq22_1, %eq22_2 : f32
          %iq22_3 = arith.addi %qstep_base, %col91 : index
          %vq22_3 = memref.load %x[%iq22_3] : memref<8388608xf32>
          %dq22_3 = arith.subf %vq22_3, %mt4_0 : f32
          %eq22_3 = math.exp %dq22_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_3 = arith.addf %nq22_2, %eq22_3 : f32
          %iq23_0 = arith.addi %qstep_base, %col92 : index
          %vq23_0 = memref.load %x[%iq23_0] : memref<8388608xf32>
          %dq23_0 = arith.subf %vq23_0, %mt4_0 : f32
          %eq23_0 = math.exp %dq23_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_0 = arith.addf %b23, %eq23_0 : f32
          %iq23_1 = arith.addi %qstep_base, %col93 : index
          %vq23_1 = memref.load %x[%iq23_1] : memref<8388608xf32>
          %dq23_1 = arith.subf %vq23_1, %mt4_0 : f32
          %eq23_1 = math.exp %dq23_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_1 = arith.addf %nq23_0, %eq23_1 : f32
          %iq23_2 = arith.addi %qstep_base, %col94 : index
          %vq23_2 = memref.load %x[%iq23_2] : memref<8388608xf32>
          %dq23_2 = arith.subf %vq23_2, %mt4_0 : f32
          %eq23_2 = math.exp %dq23_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_2 = arith.addf %nq23_1, %eq23_2 : f32
          %iq23_3 = arith.addi %qstep_base, %col95 : index
          %vq23_3 = memref.load %x[%iq23_3] : memref<8388608xf32>
          %dq23_3 = arith.subf %vq23_3, %mt4_0 : f32
          %eq23_3 = math.exp %dq23_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_3 = arith.addf %nq23_2, %eq23_3 : f32
          %iq24_0 = arith.addi %qstep_base, %col96 : index
          %vq24_0 = memref.load %x[%iq24_0] : memref<8388608xf32>
          %dq24_0 = arith.subf %vq24_0, %mt4_0 : f32
          %eq24_0 = math.exp %dq24_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_0 = arith.addf %b24, %eq24_0 : f32
          %iq24_1 = arith.addi %qstep_base, %col97 : index
          %vq24_1 = memref.load %x[%iq24_1] : memref<8388608xf32>
          %dq24_1 = arith.subf %vq24_1, %mt4_0 : f32
          %eq24_1 = math.exp %dq24_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_1 = arith.addf %nq24_0, %eq24_1 : f32
          %iq24_2 = arith.addi %qstep_base, %col98 : index
          %vq24_2 = memref.load %x[%iq24_2] : memref<8388608xf32>
          %dq24_2 = arith.subf %vq24_2, %mt4_0 : f32
          %eq24_2 = math.exp %dq24_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_2 = arith.addf %nq24_1, %eq24_2 : f32
          %iq24_3 = arith.addi %qstep_base, %col99 : index
          %vq24_3 = memref.load %x[%iq24_3] : memref<8388608xf32>
          %dq24_3 = arith.subf %vq24_3, %mt4_0 : f32
          %eq24_3 = math.exp %dq24_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_3 = arith.addf %nq24_2, %eq24_3 : f32
          %iq25_0 = arith.addi %qstep_base, %col100 : index
          %vq25_0 = memref.load %x[%iq25_0] : memref<8388608xf32>
          %dq25_0 = arith.subf %vq25_0, %mt4_0 : f32
          %eq25_0 = math.exp %dq25_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_0 = arith.addf %b25, %eq25_0 : f32
          %iq25_1 = arith.addi %qstep_base, %col101 : index
          %vq25_1 = memref.load %x[%iq25_1] : memref<8388608xf32>
          %dq25_1 = arith.subf %vq25_1, %mt4_0 : f32
          %eq25_1 = math.exp %dq25_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_1 = arith.addf %nq25_0, %eq25_1 : f32
          %iq25_2 = arith.addi %qstep_base, %col102 : index
          %vq25_2 = memref.load %x[%iq25_2] : memref<8388608xf32>
          %dq25_2 = arith.subf %vq25_2, %mt4_0 : f32
          %eq25_2 = math.exp %dq25_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_2 = arith.addf %nq25_1, %eq25_2 : f32
          %iq25_3 = arith.addi %qstep_base, %col103 : index
          %vq25_3 = memref.load %x[%iq25_3] : memref<8388608xf32>
          %dq25_3 = arith.subf %vq25_3, %mt4_0 : f32
          %eq25_3 = math.exp %dq25_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_3 = arith.addf %nq25_2, %eq25_3 : f32
          %iq26_0 = arith.addi %qstep_base, %col104 : index
          %vq26_0 = memref.load %x[%iq26_0] : memref<8388608xf32>
          %dq26_0 = arith.subf %vq26_0, %mt4_0 : f32
          %eq26_0 = math.exp %dq26_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_0 = arith.addf %b26, %eq26_0 : f32
          %iq26_1 = arith.addi %qstep_base, %col105 : index
          %vq26_1 = memref.load %x[%iq26_1] : memref<8388608xf32>
          %dq26_1 = arith.subf %vq26_1, %mt4_0 : f32
          %eq26_1 = math.exp %dq26_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_1 = arith.addf %nq26_0, %eq26_1 : f32
          %iq26_2 = arith.addi %qstep_base, %col106 : index
          %vq26_2 = memref.load %x[%iq26_2] : memref<8388608xf32>
          %dq26_2 = arith.subf %vq26_2, %mt4_0 : f32
          %eq26_2 = math.exp %dq26_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_2 = arith.addf %nq26_1, %eq26_2 : f32
          %iq26_3 = arith.addi %qstep_base, %col107 : index
          %vq26_3 = memref.load %x[%iq26_3] : memref<8388608xf32>
          %dq26_3 = arith.subf %vq26_3, %mt4_0 : f32
          %eq26_3 = math.exp %dq26_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_3 = arith.addf %nq26_2, %eq26_3 : f32
          %iq27_0 = arith.addi %qstep_base, %col108 : index
          %vq27_0 = memref.load %x[%iq27_0] : memref<8388608xf32>
          %dq27_0 = arith.subf %vq27_0, %mt4_0 : f32
          %eq27_0 = math.exp %dq27_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_0 = arith.addf %b27, %eq27_0 : f32
          %iq27_1 = arith.addi %qstep_base, %col109 : index
          %vq27_1 = memref.load %x[%iq27_1] : memref<8388608xf32>
          %dq27_1 = arith.subf %vq27_1, %mt4_0 : f32
          %eq27_1 = math.exp %dq27_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_1 = arith.addf %nq27_0, %eq27_1 : f32
          %iq27_2 = arith.addi %qstep_base, %col110 : index
          %vq27_2 = memref.load %x[%iq27_2] : memref<8388608xf32>
          %dq27_2 = arith.subf %vq27_2, %mt4_0 : f32
          %eq27_2 = math.exp %dq27_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_2 = arith.addf %nq27_1, %eq27_2 : f32
          %iq27_3 = arith.addi %qstep_base, %col111 : index
          %vq27_3 = memref.load %x[%iq27_3] : memref<8388608xf32>
          %dq27_3 = arith.subf %vq27_3, %mt4_0 : f32
          %eq27_3 = math.exp %dq27_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_3 = arith.addf %nq27_2, %eq27_3 : f32
          %iq28_0 = arith.addi %qstep_base, %col112 : index
          %vq28_0 = memref.load %x[%iq28_0] : memref<8388608xf32>
          %dq28_0 = arith.subf %vq28_0, %mt4_0 : f32
          %eq28_0 = math.exp %dq28_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_0 = arith.addf %b28, %eq28_0 : f32
          %iq28_1 = arith.addi %qstep_base, %col113 : index
          %vq28_1 = memref.load %x[%iq28_1] : memref<8388608xf32>
          %dq28_1 = arith.subf %vq28_1, %mt4_0 : f32
          %eq28_1 = math.exp %dq28_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_1 = arith.addf %nq28_0, %eq28_1 : f32
          %iq28_2 = arith.addi %qstep_base, %col114 : index
          %vq28_2 = memref.load %x[%iq28_2] : memref<8388608xf32>
          %dq28_2 = arith.subf %vq28_2, %mt4_0 : f32
          %eq28_2 = math.exp %dq28_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_2 = arith.addf %nq28_1, %eq28_2 : f32
          %iq28_3 = arith.addi %qstep_base, %col115 : index
          %vq28_3 = memref.load %x[%iq28_3] : memref<8388608xf32>
          %dq28_3 = arith.subf %vq28_3, %mt4_0 : f32
          %eq28_3 = math.exp %dq28_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_3 = arith.addf %nq28_2, %eq28_3 : f32
          %iq29_0 = arith.addi %qstep_base, %col116 : index
          %vq29_0 = memref.load %x[%iq29_0] : memref<8388608xf32>
          %dq29_0 = arith.subf %vq29_0, %mt4_0 : f32
          %eq29_0 = math.exp %dq29_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_0 = arith.addf %b29, %eq29_0 : f32
          %iq29_1 = arith.addi %qstep_base, %col117 : index
          %vq29_1 = memref.load %x[%iq29_1] : memref<8388608xf32>
          %dq29_1 = arith.subf %vq29_1, %mt4_0 : f32
          %eq29_1 = math.exp %dq29_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_1 = arith.addf %nq29_0, %eq29_1 : f32
          %iq29_2 = arith.addi %qstep_base, %col118 : index
          %vq29_2 = memref.load %x[%iq29_2] : memref<8388608xf32>
          %dq29_2 = arith.subf %vq29_2, %mt4_0 : f32
          %eq29_2 = math.exp %dq29_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_2 = arith.addf %nq29_1, %eq29_2 : f32
          %iq29_3 = arith.addi %qstep_base, %col119 : index
          %vq29_3 = memref.load %x[%iq29_3] : memref<8388608xf32>
          %dq29_3 = arith.subf %vq29_3, %mt4_0 : f32
          %eq29_3 = math.exp %dq29_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_3 = arith.addf %nq29_2, %eq29_3 : f32
          %iq30_0 = arith.addi %qstep_base, %col120 : index
          %vq30_0 = memref.load %x[%iq30_0] : memref<8388608xf32>
          %dq30_0 = arith.subf %vq30_0, %mt4_0 : f32
          %eq30_0 = math.exp %dq30_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_0 = arith.addf %b30, %eq30_0 : f32
          %iq30_1 = arith.addi %qstep_base, %col121 : index
          %vq30_1 = memref.load %x[%iq30_1] : memref<8388608xf32>
          %dq30_1 = arith.subf %vq30_1, %mt4_0 : f32
          %eq30_1 = math.exp %dq30_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_1 = arith.addf %nq30_0, %eq30_1 : f32
          %iq30_2 = arith.addi %qstep_base, %col122 : index
          %vq30_2 = memref.load %x[%iq30_2] : memref<8388608xf32>
          %dq30_2 = arith.subf %vq30_2, %mt4_0 : f32
          %eq30_2 = math.exp %dq30_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_2 = arith.addf %nq30_1, %eq30_2 : f32
          %iq30_3 = arith.addi %qstep_base, %col123 : index
          %vq30_3 = memref.load %x[%iq30_3] : memref<8388608xf32>
          %dq30_3 = arith.subf %vq30_3, %mt4_0 : f32
          %eq30_3 = math.exp %dq30_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_3 = arith.addf %nq30_2, %eq30_3 : f32
          %iq31_0 = arith.addi %qstep_base, %col124 : index
          %vq31_0 = memref.load %x[%iq31_0] : memref<8388608xf32>
          %dq31_0 = arith.subf %vq31_0, %mt4_0 : f32
          %eq31_0 = math.exp %dq31_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_0 = arith.addf %b31, %eq31_0 : f32
          %iq31_1 = arith.addi %qstep_base, %col125 : index
          %vq31_1 = memref.load %x[%iq31_1] : memref<8388608xf32>
          %dq31_1 = arith.subf %vq31_1, %mt4_0 : f32
          %eq31_1 = math.exp %dq31_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_1 = arith.addf %nq31_0, %eq31_1 : f32
          %iq31_2 = arith.addi %qstep_base, %col126 : index
          %vq31_2 = memref.load %x[%iq31_2] : memref<8388608xf32>
          %dq31_2 = arith.subf %vq31_2, %mt4_0 : f32
          %eq31_2 = math.exp %dq31_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_2 = arith.addf %nq31_1, %eq31_2 : f32
          %iq31_3 = arith.addi %qstep_base, %col127 : index
          %vq31_3 = memref.load %x[%iq31_3] : memref<8388608xf32>
          %dq31_3 = arith.subf %vq31_3, %mt4_0 : f32
          %eq31_3 = math.exp %dq31_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_3 = arith.addf %nq31_2, %eq31_3 : f32
          scf.yield %nq0_3, %nq1_3, %nq2_3, %nq3_3, %nq4_3, %nq5_3, %nq6_3, %nq7_3, %nq8_3, %nq9_3, %nq10_3, %nq11_3, %nq12_3, %nq13_3, %nq14_3, %nq15_3, %nq16_3, %nq17_3, %nq18_3, %nq19_3, %nq20_3, %nq21_3, %nq22_3, %nq23_3, %nq24_3, %nq25_3, %nq26_3, %nq27_3, %nq28_3, %nq29_3, %nq30_3, %nq31_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s16 : f32
        %st0_1 = arith.addf %s1, %s17 : f32
        %st0_2 = arith.addf %s2, %s18 : f32
        %st0_3 = arith.addf %s3, %s19 : f32
        %st0_4 = arith.addf %s4, %s20 : f32
        %st0_5 = arith.addf %s5, %s21 : f32
        %st0_6 = arith.addf %s6, %s22 : f32
        %st0_7 = arith.addf %s7, %s23 : f32
        %st0_8 = arith.addf %s8, %s24 : f32
        %st0_9 = arith.addf %s9, %s25 : f32
        %st0_10 = arith.addf %s10, %s26 : f32
        %st0_11 = arith.addf %s11, %s27 : f32
        %st0_12 = arith.addf %s12, %s28 : f32
        %st0_13 = arith.addf %s13, %s29 : f32
        %st0_14 = arith.addf %s14, %s30 : f32
        %st0_15 = arith.addf %s15, %s31 : f32
        %st1_0 = arith.addf %st0_0, %st0_8 : f32
        %st1_1 = arith.addf %st0_1, %st0_9 : f32
        %st1_2 = arith.addf %st0_2, %st0_10 : f32
        %st1_3 = arith.addf %st0_3, %st0_11 : f32
        %st1_4 = arith.addf %st0_4, %st0_12 : f32
        %st1_5 = arith.addf %st0_5, %st0_13 : f32
        %st1_6 = arith.addf %st0_6, %st0_14 : f32
        %st1_7 = arith.addf %st0_7, %st0_15 : f32
        %st2_0 = arith.addf %st1_0, %st1_4 : f32
        %st2_1 = arith.addf %st1_1, %st1_5 : f32
        %st2_2 = arith.addf %st1_2, %st1_6 : f32
        %st2_3 = arith.addf %st1_3, %st1_7 : f32
        %st3_0 = arith.addf %st2_0, %st2_2 : f32
        %st3_1 = arith.addf %st2_1, %st2_3 : f32
        %st4_0 = arith.addf %st3_0, %st3_1 : f32
        %inverse = arith.divf %unit, %st4_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<8388608xf32>
        %difference = arith.subf %xv, %mt4_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<8388608xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv2d_2(%input: memref<8388608xf32>, %weight: memref<147456xf32>, %output: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 8192 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 8192 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 256 : index
    %stride_h = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 32 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 31 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 256 : index
    %extent_w = arith.constant 256 : index
    %shift_w = arith.constant 255 : index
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
          %x = memref.load %input[%address] : memref<8388608xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_2(%x: memref<8388608xf32>, %y: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 256 : index
    %steps = arith.constant 4 : index
    %step_pitch = arith.constant 64 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %col32 = arith.constant 32 : index
    %col33 = arith.constant 33 : index
    %col34 = arith.constant 34 : index
    %col35 = arith.constant 35 : index
    %col36 = arith.constant 36 : index
    %col37 = arith.constant 37 : index
    %col38 = arith.constant 38 : index
    %col39 = arith.constant 39 : index
    %col40 = arith.constant 40 : index
    %col41 = arith.constant 41 : index
    %col42 = arith.constant 42 : index
    %col43 = arith.constant 43 : index
    %col44 = arith.constant 44 : index
    %col45 = arith.constant 45 : index
    %col46 = arith.constant 46 : index
    %col47 = arith.constant 47 : index
    %col48 = arith.constant 48 : index
    %col49 = arith.constant 49 : index
    %col50 = arith.constant 50 : index
    %col51 = arith.constant 51 : index
    %col52 = arith.constant 52 : index
    %col53 = arith.constant 53 : index
    %col54 = arith.constant 54 : index
    %col55 = arith.constant 55 : index
    %col56 = arith.constant 56 : index
    %col57 = arith.constant 57 : index
    %col58 = arith.constant 58 : index
    %col59 = arith.constant 59 : index
    %col60 = arith.constant 60 : index
    %col61 = arith.constant 61 : index
    %col62 = arith.constant 62 : index
    %col63 = arith.constant 63 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<8388608xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<8388608xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip0_2 = arith.addi %pstep_base, %col2 : index
          %vp0_2 = memref.load %x[%ip0_2] : memref<8388608xf32>
          %gtp0_2 = arith.cmpf ogt, %vp0_2, %np0_1 : f32
          %unp0_2 = arith.cmpf uno, %vp0_2, %vp0_2 : f32
          %orp0_2 = arith.select %gtp0_2, %vp0_2, %np0_1 : f32
          %np0_2 = arith.select %unp0_2, %vp0_2, %orp0_2 : f32
          %ip0_3 = arith.addi %pstep_base, %col3 : index
          %vp0_3 = memref.load %x[%ip0_3] : memref<8388608xf32>
          %gtp0_3 = arith.cmpf ogt, %vp0_3, %np0_2 : f32
          %unp0_3 = arith.cmpf uno, %vp0_3, %vp0_3 : f32
          %orp0_3 = arith.select %gtp0_3, %vp0_3, %np0_2 : f32
          %np0_3 = arith.select %unp0_3, %vp0_3, %orp0_3 : f32
          %ip1_0 = arith.addi %pstep_base, %col4 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<8388608xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col5 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<8388608xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip1_2 = arith.addi %pstep_base, %col6 : index
          %vp1_2 = memref.load %x[%ip1_2] : memref<8388608xf32>
          %gtp1_2 = arith.cmpf ogt, %vp1_2, %np1_1 : f32
          %unp1_2 = arith.cmpf uno, %vp1_2, %vp1_2 : f32
          %orp1_2 = arith.select %gtp1_2, %vp1_2, %np1_1 : f32
          %np1_2 = arith.select %unp1_2, %vp1_2, %orp1_2 : f32
          %ip1_3 = arith.addi %pstep_base, %col7 : index
          %vp1_3 = memref.load %x[%ip1_3] : memref<8388608xf32>
          %gtp1_3 = arith.cmpf ogt, %vp1_3, %np1_2 : f32
          %unp1_3 = arith.cmpf uno, %vp1_3, %vp1_3 : f32
          %orp1_3 = arith.select %gtp1_3, %vp1_3, %np1_2 : f32
          %np1_3 = arith.select %unp1_3, %vp1_3, %orp1_3 : f32
          %ip2_0 = arith.addi %pstep_base, %col8 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<8388608xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col9 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<8388608xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip2_2 = arith.addi %pstep_base, %col10 : index
          %vp2_2 = memref.load %x[%ip2_2] : memref<8388608xf32>
          %gtp2_2 = arith.cmpf ogt, %vp2_2, %np2_1 : f32
          %unp2_2 = arith.cmpf uno, %vp2_2, %vp2_2 : f32
          %orp2_2 = arith.select %gtp2_2, %vp2_2, %np2_1 : f32
          %np2_2 = arith.select %unp2_2, %vp2_2, %orp2_2 : f32
          %ip2_3 = arith.addi %pstep_base, %col11 : index
          %vp2_3 = memref.load %x[%ip2_3] : memref<8388608xf32>
          %gtp2_3 = arith.cmpf ogt, %vp2_3, %np2_2 : f32
          %unp2_3 = arith.cmpf uno, %vp2_3, %vp2_3 : f32
          %orp2_3 = arith.select %gtp2_3, %vp2_3, %np2_2 : f32
          %np2_3 = arith.select %unp2_3, %vp2_3, %orp2_3 : f32
          %ip3_0 = arith.addi %pstep_base, %col12 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<8388608xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col13 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<8388608xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip3_2 = arith.addi %pstep_base, %col14 : index
          %vp3_2 = memref.load %x[%ip3_2] : memref<8388608xf32>
          %gtp3_2 = arith.cmpf ogt, %vp3_2, %np3_1 : f32
          %unp3_2 = arith.cmpf uno, %vp3_2, %vp3_2 : f32
          %orp3_2 = arith.select %gtp3_2, %vp3_2, %np3_1 : f32
          %np3_2 = arith.select %unp3_2, %vp3_2, %orp3_2 : f32
          %ip3_3 = arith.addi %pstep_base, %col15 : index
          %vp3_3 = memref.load %x[%ip3_3] : memref<8388608xf32>
          %gtp3_3 = arith.cmpf ogt, %vp3_3, %np3_2 : f32
          %unp3_3 = arith.cmpf uno, %vp3_3, %vp3_3 : f32
          %orp3_3 = arith.select %gtp3_3, %vp3_3, %np3_2 : f32
          %np3_3 = arith.select %unp3_3, %vp3_3, %orp3_3 : f32
          %ip4_0 = arith.addi %pstep_base, %col16 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<8388608xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col17 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<8388608xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip4_2 = arith.addi %pstep_base, %col18 : index
          %vp4_2 = memref.load %x[%ip4_2] : memref<8388608xf32>
          %gtp4_2 = arith.cmpf ogt, %vp4_2, %np4_1 : f32
          %unp4_2 = arith.cmpf uno, %vp4_2, %vp4_2 : f32
          %orp4_2 = arith.select %gtp4_2, %vp4_2, %np4_1 : f32
          %np4_2 = arith.select %unp4_2, %vp4_2, %orp4_2 : f32
          %ip4_3 = arith.addi %pstep_base, %col19 : index
          %vp4_3 = memref.load %x[%ip4_3] : memref<8388608xf32>
          %gtp4_3 = arith.cmpf ogt, %vp4_3, %np4_2 : f32
          %unp4_3 = arith.cmpf uno, %vp4_3, %vp4_3 : f32
          %orp4_3 = arith.select %gtp4_3, %vp4_3, %np4_2 : f32
          %np4_3 = arith.select %unp4_3, %vp4_3, %orp4_3 : f32
          %ip5_0 = arith.addi %pstep_base, %col20 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<8388608xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col21 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<8388608xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip5_2 = arith.addi %pstep_base, %col22 : index
          %vp5_2 = memref.load %x[%ip5_2] : memref<8388608xf32>
          %gtp5_2 = arith.cmpf ogt, %vp5_2, %np5_1 : f32
          %unp5_2 = arith.cmpf uno, %vp5_2, %vp5_2 : f32
          %orp5_2 = arith.select %gtp5_2, %vp5_2, %np5_1 : f32
          %np5_2 = arith.select %unp5_2, %vp5_2, %orp5_2 : f32
          %ip5_3 = arith.addi %pstep_base, %col23 : index
          %vp5_3 = memref.load %x[%ip5_3] : memref<8388608xf32>
          %gtp5_3 = arith.cmpf ogt, %vp5_3, %np5_2 : f32
          %unp5_3 = arith.cmpf uno, %vp5_3, %vp5_3 : f32
          %orp5_3 = arith.select %gtp5_3, %vp5_3, %np5_2 : f32
          %np5_3 = arith.select %unp5_3, %vp5_3, %orp5_3 : f32
          %ip6_0 = arith.addi %pstep_base, %col24 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<8388608xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col25 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<8388608xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip6_2 = arith.addi %pstep_base, %col26 : index
          %vp6_2 = memref.load %x[%ip6_2] : memref<8388608xf32>
          %gtp6_2 = arith.cmpf ogt, %vp6_2, %np6_1 : f32
          %unp6_2 = arith.cmpf uno, %vp6_2, %vp6_2 : f32
          %orp6_2 = arith.select %gtp6_2, %vp6_2, %np6_1 : f32
          %np6_2 = arith.select %unp6_2, %vp6_2, %orp6_2 : f32
          %ip6_3 = arith.addi %pstep_base, %col27 : index
          %vp6_3 = memref.load %x[%ip6_3] : memref<8388608xf32>
          %gtp6_3 = arith.cmpf ogt, %vp6_3, %np6_2 : f32
          %unp6_3 = arith.cmpf uno, %vp6_3, %vp6_3 : f32
          %orp6_3 = arith.select %gtp6_3, %vp6_3, %np6_2 : f32
          %np6_3 = arith.select %unp6_3, %vp6_3, %orp6_3 : f32
          %ip7_0 = arith.addi %pstep_base, %col28 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<8388608xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col29 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<8388608xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip7_2 = arith.addi %pstep_base, %col30 : index
          %vp7_2 = memref.load %x[%ip7_2] : memref<8388608xf32>
          %gtp7_2 = arith.cmpf ogt, %vp7_2, %np7_1 : f32
          %unp7_2 = arith.cmpf uno, %vp7_2, %vp7_2 : f32
          %orp7_2 = arith.select %gtp7_2, %vp7_2, %np7_1 : f32
          %np7_2 = arith.select %unp7_2, %vp7_2, %orp7_2 : f32
          %ip7_3 = arith.addi %pstep_base, %col31 : index
          %vp7_3 = memref.load %x[%ip7_3] : memref<8388608xf32>
          %gtp7_3 = arith.cmpf ogt, %vp7_3, %np7_2 : f32
          %unp7_3 = arith.cmpf uno, %vp7_3, %vp7_3 : f32
          %orp7_3 = arith.select %gtp7_3, %vp7_3, %np7_2 : f32
          %np7_3 = arith.select %unp7_3, %vp7_3, %orp7_3 : f32
          %ip8_0 = arith.addi %pstep_base, %col32 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<8388608xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip8_1 = arith.addi %pstep_base, %col33 : index
          %vp8_1 = memref.load %x[%ip8_1] : memref<8388608xf32>
          %gtp8_1 = arith.cmpf ogt, %vp8_1, %np8_0 : f32
          %unp8_1 = arith.cmpf uno, %vp8_1, %vp8_1 : f32
          %orp8_1 = arith.select %gtp8_1, %vp8_1, %np8_0 : f32
          %np8_1 = arith.select %unp8_1, %vp8_1, %orp8_1 : f32
          %ip8_2 = arith.addi %pstep_base, %col34 : index
          %vp8_2 = memref.load %x[%ip8_2] : memref<8388608xf32>
          %gtp8_2 = arith.cmpf ogt, %vp8_2, %np8_1 : f32
          %unp8_2 = arith.cmpf uno, %vp8_2, %vp8_2 : f32
          %orp8_2 = arith.select %gtp8_2, %vp8_2, %np8_1 : f32
          %np8_2 = arith.select %unp8_2, %vp8_2, %orp8_2 : f32
          %ip8_3 = arith.addi %pstep_base, %col35 : index
          %vp8_3 = memref.load %x[%ip8_3] : memref<8388608xf32>
          %gtp8_3 = arith.cmpf ogt, %vp8_3, %np8_2 : f32
          %unp8_3 = arith.cmpf uno, %vp8_3, %vp8_3 : f32
          %orp8_3 = arith.select %gtp8_3, %vp8_3, %np8_2 : f32
          %np8_3 = arith.select %unp8_3, %vp8_3, %orp8_3 : f32
          %ip9_0 = arith.addi %pstep_base, %col36 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<8388608xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip9_1 = arith.addi %pstep_base, %col37 : index
          %vp9_1 = memref.load %x[%ip9_1] : memref<8388608xf32>
          %gtp9_1 = arith.cmpf ogt, %vp9_1, %np9_0 : f32
          %unp9_1 = arith.cmpf uno, %vp9_1, %vp9_1 : f32
          %orp9_1 = arith.select %gtp9_1, %vp9_1, %np9_0 : f32
          %np9_1 = arith.select %unp9_1, %vp9_1, %orp9_1 : f32
          %ip9_2 = arith.addi %pstep_base, %col38 : index
          %vp9_2 = memref.load %x[%ip9_2] : memref<8388608xf32>
          %gtp9_2 = arith.cmpf ogt, %vp9_2, %np9_1 : f32
          %unp9_2 = arith.cmpf uno, %vp9_2, %vp9_2 : f32
          %orp9_2 = arith.select %gtp9_2, %vp9_2, %np9_1 : f32
          %np9_2 = arith.select %unp9_2, %vp9_2, %orp9_2 : f32
          %ip9_3 = arith.addi %pstep_base, %col39 : index
          %vp9_3 = memref.load %x[%ip9_3] : memref<8388608xf32>
          %gtp9_3 = arith.cmpf ogt, %vp9_3, %np9_2 : f32
          %unp9_3 = arith.cmpf uno, %vp9_3, %vp9_3 : f32
          %orp9_3 = arith.select %gtp9_3, %vp9_3, %np9_2 : f32
          %np9_3 = arith.select %unp9_3, %vp9_3, %orp9_3 : f32
          %ip10_0 = arith.addi %pstep_base, %col40 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<8388608xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip10_1 = arith.addi %pstep_base, %col41 : index
          %vp10_1 = memref.load %x[%ip10_1] : memref<8388608xf32>
          %gtp10_1 = arith.cmpf ogt, %vp10_1, %np10_0 : f32
          %unp10_1 = arith.cmpf uno, %vp10_1, %vp10_1 : f32
          %orp10_1 = arith.select %gtp10_1, %vp10_1, %np10_0 : f32
          %np10_1 = arith.select %unp10_1, %vp10_1, %orp10_1 : f32
          %ip10_2 = arith.addi %pstep_base, %col42 : index
          %vp10_2 = memref.load %x[%ip10_2] : memref<8388608xf32>
          %gtp10_2 = arith.cmpf ogt, %vp10_2, %np10_1 : f32
          %unp10_2 = arith.cmpf uno, %vp10_2, %vp10_2 : f32
          %orp10_2 = arith.select %gtp10_2, %vp10_2, %np10_1 : f32
          %np10_2 = arith.select %unp10_2, %vp10_2, %orp10_2 : f32
          %ip10_3 = arith.addi %pstep_base, %col43 : index
          %vp10_3 = memref.load %x[%ip10_3] : memref<8388608xf32>
          %gtp10_3 = arith.cmpf ogt, %vp10_3, %np10_2 : f32
          %unp10_3 = arith.cmpf uno, %vp10_3, %vp10_3 : f32
          %orp10_3 = arith.select %gtp10_3, %vp10_3, %np10_2 : f32
          %np10_3 = arith.select %unp10_3, %vp10_3, %orp10_3 : f32
          %ip11_0 = arith.addi %pstep_base, %col44 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<8388608xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip11_1 = arith.addi %pstep_base, %col45 : index
          %vp11_1 = memref.load %x[%ip11_1] : memref<8388608xf32>
          %gtp11_1 = arith.cmpf ogt, %vp11_1, %np11_0 : f32
          %unp11_1 = arith.cmpf uno, %vp11_1, %vp11_1 : f32
          %orp11_1 = arith.select %gtp11_1, %vp11_1, %np11_0 : f32
          %np11_1 = arith.select %unp11_1, %vp11_1, %orp11_1 : f32
          %ip11_2 = arith.addi %pstep_base, %col46 : index
          %vp11_2 = memref.load %x[%ip11_2] : memref<8388608xf32>
          %gtp11_2 = arith.cmpf ogt, %vp11_2, %np11_1 : f32
          %unp11_2 = arith.cmpf uno, %vp11_2, %vp11_2 : f32
          %orp11_2 = arith.select %gtp11_2, %vp11_2, %np11_1 : f32
          %np11_2 = arith.select %unp11_2, %vp11_2, %orp11_2 : f32
          %ip11_3 = arith.addi %pstep_base, %col47 : index
          %vp11_3 = memref.load %x[%ip11_3] : memref<8388608xf32>
          %gtp11_3 = arith.cmpf ogt, %vp11_3, %np11_2 : f32
          %unp11_3 = arith.cmpf uno, %vp11_3, %vp11_3 : f32
          %orp11_3 = arith.select %gtp11_3, %vp11_3, %np11_2 : f32
          %np11_3 = arith.select %unp11_3, %vp11_3, %orp11_3 : f32
          %ip12_0 = arith.addi %pstep_base, %col48 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<8388608xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip12_1 = arith.addi %pstep_base, %col49 : index
          %vp12_1 = memref.load %x[%ip12_1] : memref<8388608xf32>
          %gtp12_1 = arith.cmpf ogt, %vp12_1, %np12_0 : f32
          %unp12_1 = arith.cmpf uno, %vp12_1, %vp12_1 : f32
          %orp12_1 = arith.select %gtp12_1, %vp12_1, %np12_0 : f32
          %np12_1 = arith.select %unp12_1, %vp12_1, %orp12_1 : f32
          %ip12_2 = arith.addi %pstep_base, %col50 : index
          %vp12_2 = memref.load %x[%ip12_2] : memref<8388608xf32>
          %gtp12_2 = arith.cmpf ogt, %vp12_2, %np12_1 : f32
          %unp12_2 = arith.cmpf uno, %vp12_2, %vp12_2 : f32
          %orp12_2 = arith.select %gtp12_2, %vp12_2, %np12_1 : f32
          %np12_2 = arith.select %unp12_2, %vp12_2, %orp12_2 : f32
          %ip12_3 = arith.addi %pstep_base, %col51 : index
          %vp12_3 = memref.load %x[%ip12_3] : memref<8388608xf32>
          %gtp12_3 = arith.cmpf ogt, %vp12_3, %np12_2 : f32
          %unp12_3 = arith.cmpf uno, %vp12_3, %vp12_3 : f32
          %orp12_3 = arith.select %gtp12_3, %vp12_3, %np12_2 : f32
          %np12_3 = arith.select %unp12_3, %vp12_3, %orp12_3 : f32
          %ip13_0 = arith.addi %pstep_base, %col52 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<8388608xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip13_1 = arith.addi %pstep_base, %col53 : index
          %vp13_1 = memref.load %x[%ip13_1] : memref<8388608xf32>
          %gtp13_1 = arith.cmpf ogt, %vp13_1, %np13_0 : f32
          %unp13_1 = arith.cmpf uno, %vp13_1, %vp13_1 : f32
          %orp13_1 = arith.select %gtp13_1, %vp13_1, %np13_0 : f32
          %np13_1 = arith.select %unp13_1, %vp13_1, %orp13_1 : f32
          %ip13_2 = arith.addi %pstep_base, %col54 : index
          %vp13_2 = memref.load %x[%ip13_2] : memref<8388608xf32>
          %gtp13_2 = arith.cmpf ogt, %vp13_2, %np13_1 : f32
          %unp13_2 = arith.cmpf uno, %vp13_2, %vp13_2 : f32
          %orp13_2 = arith.select %gtp13_2, %vp13_2, %np13_1 : f32
          %np13_2 = arith.select %unp13_2, %vp13_2, %orp13_2 : f32
          %ip13_3 = arith.addi %pstep_base, %col55 : index
          %vp13_3 = memref.load %x[%ip13_3] : memref<8388608xf32>
          %gtp13_3 = arith.cmpf ogt, %vp13_3, %np13_2 : f32
          %unp13_3 = arith.cmpf uno, %vp13_3, %vp13_3 : f32
          %orp13_3 = arith.select %gtp13_3, %vp13_3, %np13_2 : f32
          %np13_3 = arith.select %unp13_3, %vp13_3, %orp13_3 : f32
          %ip14_0 = arith.addi %pstep_base, %col56 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<8388608xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip14_1 = arith.addi %pstep_base, %col57 : index
          %vp14_1 = memref.load %x[%ip14_1] : memref<8388608xf32>
          %gtp14_1 = arith.cmpf ogt, %vp14_1, %np14_0 : f32
          %unp14_1 = arith.cmpf uno, %vp14_1, %vp14_1 : f32
          %orp14_1 = arith.select %gtp14_1, %vp14_1, %np14_0 : f32
          %np14_1 = arith.select %unp14_1, %vp14_1, %orp14_1 : f32
          %ip14_2 = arith.addi %pstep_base, %col58 : index
          %vp14_2 = memref.load %x[%ip14_2] : memref<8388608xf32>
          %gtp14_2 = arith.cmpf ogt, %vp14_2, %np14_1 : f32
          %unp14_2 = arith.cmpf uno, %vp14_2, %vp14_2 : f32
          %orp14_2 = arith.select %gtp14_2, %vp14_2, %np14_1 : f32
          %np14_2 = arith.select %unp14_2, %vp14_2, %orp14_2 : f32
          %ip14_3 = arith.addi %pstep_base, %col59 : index
          %vp14_3 = memref.load %x[%ip14_3] : memref<8388608xf32>
          %gtp14_3 = arith.cmpf ogt, %vp14_3, %np14_2 : f32
          %unp14_3 = arith.cmpf uno, %vp14_3, %vp14_3 : f32
          %orp14_3 = arith.select %gtp14_3, %vp14_3, %np14_2 : f32
          %np14_3 = arith.select %unp14_3, %vp14_3, %orp14_3 : f32
          %ip15_0 = arith.addi %pstep_base, %col60 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<8388608xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip15_1 = arith.addi %pstep_base, %col61 : index
          %vp15_1 = memref.load %x[%ip15_1] : memref<8388608xf32>
          %gtp15_1 = arith.cmpf ogt, %vp15_1, %np15_0 : f32
          %unp15_1 = arith.cmpf uno, %vp15_1, %vp15_1 : f32
          %orp15_1 = arith.select %gtp15_1, %vp15_1, %np15_0 : f32
          %np15_1 = arith.select %unp15_1, %vp15_1, %orp15_1 : f32
          %ip15_2 = arith.addi %pstep_base, %col62 : index
          %vp15_2 = memref.load %x[%ip15_2] : memref<8388608xf32>
          %gtp15_2 = arith.cmpf ogt, %vp15_2, %np15_1 : f32
          %unp15_2 = arith.cmpf uno, %vp15_2, %vp15_2 : f32
          %orp15_2 = arith.select %gtp15_2, %vp15_2, %np15_1 : f32
          %np15_2 = arith.select %unp15_2, %vp15_2, %orp15_2 : f32
          %ip15_3 = arith.addi %pstep_base, %col63 : index
          %vp15_3 = memref.load %x[%ip15_3] : memref<8388608xf32>
          %gtp15_3 = arith.cmpf ogt, %vp15_3, %np15_2 : f32
          %unp15_3 = arith.cmpf uno, %vp15_3, %vp15_3 : f32
          %orp15_3 = arith.select %gtp15_3, %vp15_3, %np15_2 : f32
          %np15_3 = arith.select %unp15_3, %vp15_3, %orp15_3 : f32
          scf.yield %np0_3, %np1_3, %np2_3, %np3_3, %np4_3, %np5_3, %np6_3, %np7_3, %np8_3, %np9_3, %np10_3, %np11_3, %np12_3, %np13_3, %np14_3, %np15_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m8, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m8, %m8 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m8, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m8, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m9, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m9, %m9 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m9, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m9, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m10, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m10, %m10 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m10, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m10, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m11, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m11, %m11 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m11, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m11, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m12, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m12, %m12 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m12, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m12, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m13, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m13, %m13 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m13, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m13, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m14, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m14, %m14 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m14, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m14, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m15, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m15, %m15 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m15, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m15, %ormt0_7 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_4, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_4, %mt0_4 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_4, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_4, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_5, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_5, %mt0_5 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_5, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_5, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_6, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_6, %mt0_6 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_6, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_6, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_7, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_7, %mt0_7 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_7, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_7, %ormt1_3 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_2, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_2, %mt1_2 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_2, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_2, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_3, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_3, %mt1_3 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_3, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_3, %ormt2_1 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_1, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_1, %mt2_1 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_1, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_1, %ormt3_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<8388608xf32>
          %dq0_0 = arith.subf %vq0_0, %mt3_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<8388608xf32>
          %dq0_1 = arith.subf %vq0_1, %mt3_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq0_2 = arith.addi %qstep_base, %col2 : index
          %vq0_2 = memref.load %x[%iq0_2] : memref<8388608xf32>
          %dq0_2 = arith.subf %vq0_2, %mt3_0 : f32
          %eq0_2 = math.exp %dq0_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_2 = arith.addf %nq0_1, %eq0_2 : f32
          %iq0_3 = arith.addi %qstep_base, %col3 : index
          %vq0_3 = memref.load %x[%iq0_3] : memref<8388608xf32>
          %dq0_3 = arith.subf %vq0_3, %mt3_0 : f32
          %eq0_3 = math.exp %dq0_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_3 = arith.addf %nq0_2, %eq0_3 : f32
          %iq1_0 = arith.addi %qstep_base, %col4 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<8388608xf32>
          %dq1_0 = arith.subf %vq1_0, %mt3_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col5 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<8388608xf32>
          %dq1_1 = arith.subf %vq1_1, %mt3_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq1_2 = arith.addi %qstep_base, %col6 : index
          %vq1_2 = memref.load %x[%iq1_2] : memref<8388608xf32>
          %dq1_2 = arith.subf %vq1_2, %mt3_0 : f32
          %eq1_2 = math.exp %dq1_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_2 = arith.addf %nq1_1, %eq1_2 : f32
          %iq1_3 = arith.addi %qstep_base, %col7 : index
          %vq1_3 = memref.load %x[%iq1_3] : memref<8388608xf32>
          %dq1_3 = arith.subf %vq1_3, %mt3_0 : f32
          %eq1_3 = math.exp %dq1_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_3 = arith.addf %nq1_2, %eq1_3 : f32
          %iq2_0 = arith.addi %qstep_base, %col8 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<8388608xf32>
          %dq2_0 = arith.subf %vq2_0, %mt3_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col9 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<8388608xf32>
          %dq2_1 = arith.subf %vq2_1, %mt3_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq2_2 = arith.addi %qstep_base, %col10 : index
          %vq2_2 = memref.load %x[%iq2_2] : memref<8388608xf32>
          %dq2_2 = arith.subf %vq2_2, %mt3_0 : f32
          %eq2_2 = math.exp %dq2_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_2 = arith.addf %nq2_1, %eq2_2 : f32
          %iq2_3 = arith.addi %qstep_base, %col11 : index
          %vq2_3 = memref.load %x[%iq2_3] : memref<8388608xf32>
          %dq2_3 = arith.subf %vq2_3, %mt3_0 : f32
          %eq2_3 = math.exp %dq2_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_3 = arith.addf %nq2_2, %eq2_3 : f32
          %iq3_0 = arith.addi %qstep_base, %col12 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<8388608xf32>
          %dq3_0 = arith.subf %vq3_0, %mt3_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col13 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<8388608xf32>
          %dq3_1 = arith.subf %vq3_1, %mt3_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq3_2 = arith.addi %qstep_base, %col14 : index
          %vq3_2 = memref.load %x[%iq3_2] : memref<8388608xf32>
          %dq3_2 = arith.subf %vq3_2, %mt3_0 : f32
          %eq3_2 = math.exp %dq3_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_2 = arith.addf %nq3_1, %eq3_2 : f32
          %iq3_3 = arith.addi %qstep_base, %col15 : index
          %vq3_3 = memref.load %x[%iq3_3] : memref<8388608xf32>
          %dq3_3 = arith.subf %vq3_3, %mt3_0 : f32
          %eq3_3 = math.exp %dq3_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_3 = arith.addf %nq3_2, %eq3_3 : f32
          %iq4_0 = arith.addi %qstep_base, %col16 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<8388608xf32>
          %dq4_0 = arith.subf %vq4_0, %mt3_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col17 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<8388608xf32>
          %dq4_1 = arith.subf %vq4_1, %mt3_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq4_2 = arith.addi %qstep_base, %col18 : index
          %vq4_2 = memref.load %x[%iq4_2] : memref<8388608xf32>
          %dq4_2 = arith.subf %vq4_2, %mt3_0 : f32
          %eq4_2 = math.exp %dq4_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_2 = arith.addf %nq4_1, %eq4_2 : f32
          %iq4_3 = arith.addi %qstep_base, %col19 : index
          %vq4_3 = memref.load %x[%iq4_3] : memref<8388608xf32>
          %dq4_3 = arith.subf %vq4_3, %mt3_0 : f32
          %eq4_3 = math.exp %dq4_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_3 = arith.addf %nq4_2, %eq4_3 : f32
          %iq5_0 = arith.addi %qstep_base, %col20 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<8388608xf32>
          %dq5_0 = arith.subf %vq5_0, %mt3_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col21 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<8388608xf32>
          %dq5_1 = arith.subf %vq5_1, %mt3_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq5_2 = arith.addi %qstep_base, %col22 : index
          %vq5_2 = memref.load %x[%iq5_2] : memref<8388608xf32>
          %dq5_2 = arith.subf %vq5_2, %mt3_0 : f32
          %eq5_2 = math.exp %dq5_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_2 = arith.addf %nq5_1, %eq5_2 : f32
          %iq5_3 = arith.addi %qstep_base, %col23 : index
          %vq5_3 = memref.load %x[%iq5_3] : memref<8388608xf32>
          %dq5_3 = arith.subf %vq5_3, %mt3_0 : f32
          %eq5_3 = math.exp %dq5_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_3 = arith.addf %nq5_2, %eq5_3 : f32
          %iq6_0 = arith.addi %qstep_base, %col24 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<8388608xf32>
          %dq6_0 = arith.subf %vq6_0, %mt3_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col25 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<8388608xf32>
          %dq6_1 = arith.subf %vq6_1, %mt3_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq6_2 = arith.addi %qstep_base, %col26 : index
          %vq6_2 = memref.load %x[%iq6_2] : memref<8388608xf32>
          %dq6_2 = arith.subf %vq6_2, %mt3_0 : f32
          %eq6_2 = math.exp %dq6_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_2 = arith.addf %nq6_1, %eq6_2 : f32
          %iq6_3 = arith.addi %qstep_base, %col27 : index
          %vq6_3 = memref.load %x[%iq6_3] : memref<8388608xf32>
          %dq6_3 = arith.subf %vq6_3, %mt3_0 : f32
          %eq6_3 = math.exp %dq6_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_3 = arith.addf %nq6_2, %eq6_3 : f32
          %iq7_0 = arith.addi %qstep_base, %col28 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<8388608xf32>
          %dq7_0 = arith.subf %vq7_0, %mt3_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col29 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<8388608xf32>
          %dq7_1 = arith.subf %vq7_1, %mt3_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq7_2 = arith.addi %qstep_base, %col30 : index
          %vq7_2 = memref.load %x[%iq7_2] : memref<8388608xf32>
          %dq7_2 = arith.subf %vq7_2, %mt3_0 : f32
          %eq7_2 = math.exp %dq7_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_2 = arith.addf %nq7_1, %eq7_2 : f32
          %iq7_3 = arith.addi %qstep_base, %col31 : index
          %vq7_3 = memref.load %x[%iq7_3] : memref<8388608xf32>
          %dq7_3 = arith.subf %vq7_3, %mt3_0 : f32
          %eq7_3 = math.exp %dq7_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_3 = arith.addf %nq7_2, %eq7_3 : f32
          %iq8_0 = arith.addi %qstep_base, %col32 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<8388608xf32>
          %dq8_0 = arith.subf %vq8_0, %mt3_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq8_1 = arith.addi %qstep_base, %col33 : index
          %vq8_1 = memref.load %x[%iq8_1] : memref<8388608xf32>
          %dq8_1 = arith.subf %vq8_1, %mt3_0 : f32
          %eq8_1 = math.exp %dq8_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_1 = arith.addf %nq8_0, %eq8_1 : f32
          %iq8_2 = arith.addi %qstep_base, %col34 : index
          %vq8_2 = memref.load %x[%iq8_2] : memref<8388608xf32>
          %dq8_2 = arith.subf %vq8_2, %mt3_0 : f32
          %eq8_2 = math.exp %dq8_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_2 = arith.addf %nq8_1, %eq8_2 : f32
          %iq8_3 = arith.addi %qstep_base, %col35 : index
          %vq8_3 = memref.load %x[%iq8_3] : memref<8388608xf32>
          %dq8_3 = arith.subf %vq8_3, %mt3_0 : f32
          %eq8_3 = math.exp %dq8_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_3 = arith.addf %nq8_2, %eq8_3 : f32
          %iq9_0 = arith.addi %qstep_base, %col36 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<8388608xf32>
          %dq9_0 = arith.subf %vq9_0, %mt3_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq9_1 = arith.addi %qstep_base, %col37 : index
          %vq9_1 = memref.load %x[%iq9_1] : memref<8388608xf32>
          %dq9_1 = arith.subf %vq9_1, %mt3_0 : f32
          %eq9_1 = math.exp %dq9_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_1 = arith.addf %nq9_0, %eq9_1 : f32
          %iq9_2 = arith.addi %qstep_base, %col38 : index
          %vq9_2 = memref.load %x[%iq9_2] : memref<8388608xf32>
          %dq9_2 = arith.subf %vq9_2, %mt3_0 : f32
          %eq9_2 = math.exp %dq9_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_2 = arith.addf %nq9_1, %eq9_2 : f32
          %iq9_3 = arith.addi %qstep_base, %col39 : index
          %vq9_3 = memref.load %x[%iq9_3] : memref<8388608xf32>
          %dq9_3 = arith.subf %vq9_3, %mt3_0 : f32
          %eq9_3 = math.exp %dq9_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_3 = arith.addf %nq9_2, %eq9_3 : f32
          %iq10_0 = arith.addi %qstep_base, %col40 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<8388608xf32>
          %dq10_0 = arith.subf %vq10_0, %mt3_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq10_1 = arith.addi %qstep_base, %col41 : index
          %vq10_1 = memref.load %x[%iq10_1] : memref<8388608xf32>
          %dq10_1 = arith.subf %vq10_1, %mt3_0 : f32
          %eq10_1 = math.exp %dq10_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_1 = arith.addf %nq10_0, %eq10_1 : f32
          %iq10_2 = arith.addi %qstep_base, %col42 : index
          %vq10_2 = memref.load %x[%iq10_2] : memref<8388608xf32>
          %dq10_2 = arith.subf %vq10_2, %mt3_0 : f32
          %eq10_2 = math.exp %dq10_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_2 = arith.addf %nq10_1, %eq10_2 : f32
          %iq10_3 = arith.addi %qstep_base, %col43 : index
          %vq10_3 = memref.load %x[%iq10_3] : memref<8388608xf32>
          %dq10_3 = arith.subf %vq10_3, %mt3_0 : f32
          %eq10_3 = math.exp %dq10_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_3 = arith.addf %nq10_2, %eq10_3 : f32
          %iq11_0 = arith.addi %qstep_base, %col44 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<8388608xf32>
          %dq11_0 = arith.subf %vq11_0, %mt3_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq11_1 = arith.addi %qstep_base, %col45 : index
          %vq11_1 = memref.load %x[%iq11_1] : memref<8388608xf32>
          %dq11_1 = arith.subf %vq11_1, %mt3_0 : f32
          %eq11_1 = math.exp %dq11_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_1 = arith.addf %nq11_0, %eq11_1 : f32
          %iq11_2 = arith.addi %qstep_base, %col46 : index
          %vq11_2 = memref.load %x[%iq11_2] : memref<8388608xf32>
          %dq11_2 = arith.subf %vq11_2, %mt3_0 : f32
          %eq11_2 = math.exp %dq11_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_2 = arith.addf %nq11_1, %eq11_2 : f32
          %iq11_3 = arith.addi %qstep_base, %col47 : index
          %vq11_3 = memref.load %x[%iq11_3] : memref<8388608xf32>
          %dq11_3 = arith.subf %vq11_3, %mt3_0 : f32
          %eq11_3 = math.exp %dq11_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_3 = arith.addf %nq11_2, %eq11_3 : f32
          %iq12_0 = arith.addi %qstep_base, %col48 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<8388608xf32>
          %dq12_0 = arith.subf %vq12_0, %mt3_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq12_1 = arith.addi %qstep_base, %col49 : index
          %vq12_1 = memref.load %x[%iq12_1] : memref<8388608xf32>
          %dq12_1 = arith.subf %vq12_1, %mt3_0 : f32
          %eq12_1 = math.exp %dq12_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_1 = arith.addf %nq12_0, %eq12_1 : f32
          %iq12_2 = arith.addi %qstep_base, %col50 : index
          %vq12_2 = memref.load %x[%iq12_2] : memref<8388608xf32>
          %dq12_2 = arith.subf %vq12_2, %mt3_0 : f32
          %eq12_2 = math.exp %dq12_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_2 = arith.addf %nq12_1, %eq12_2 : f32
          %iq12_3 = arith.addi %qstep_base, %col51 : index
          %vq12_3 = memref.load %x[%iq12_3] : memref<8388608xf32>
          %dq12_3 = arith.subf %vq12_3, %mt3_0 : f32
          %eq12_3 = math.exp %dq12_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_3 = arith.addf %nq12_2, %eq12_3 : f32
          %iq13_0 = arith.addi %qstep_base, %col52 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<8388608xf32>
          %dq13_0 = arith.subf %vq13_0, %mt3_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq13_1 = arith.addi %qstep_base, %col53 : index
          %vq13_1 = memref.load %x[%iq13_1] : memref<8388608xf32>
          %dq13_1 = arith.subf %vq13_1, %mt3_0 : f32
          %eq13_1 = math.exp %dq13_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_1 = arith.addf %nq13_0, %eq13_1 : f32
          %iq13_2 = arith.addi %qstep_base, %col54 : index
          %vq13_2 = memref.load %x[%iq13_2] : memref<8388608xf32>
          %dq13_2 = arith.subf %vq13_2, %mt3_0 : f32
          %eq13_2 = math.exp %dq13_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_2 = arith.addf %nq13_1, %eq13_2 : f32
          %iq13_3 = arith.addi %qstep_base, %col55 : index
          %vq13_3 = memref.load %x[%iq13_3] : memref<8388608xf32>
          %dq13_3 = arith.subf %vq13_3, %mt3_0 : f32
          %eq13_3 = math.exp %dq13_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_3 = arith.addf %nq13_2, %eq13_3 : f32
          %iq14_0 = arith.addi %qstep_base, %col56 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<8388608xf32>
          %dq14_0 = arith.subf %vq14_0, %mt3_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq14_1 = arith.addi %qstep_base, %col57 : index
          %vq14_1 = memref.load %x[%iq14_1] : memref<8388608xf32>
          %dq14_1 = arith.subf %vq14_1, %mt3_0 : f32
          %eq14_1 = math.exp %dq14_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_1 = arith.addf %nq14_0, %eq14_1 : f32
          %iq14_2 = arith.addi %qstep_base, %col58 : index
          %vq14_2 = memref.load %x[%iq14_2] : memref<8388608xf32>
          %dq14_2 = arith.subf %vq14_2, %mt3_0 : f32
          %eq14_2 = math.exp %dq14_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_2 = arith.addf %nq14_1, %eq14_2 : f32
          %iq14_3 = arith.addi %qstep_base, %col59 : index
          %vq14_3 = memref.load %x[%iq14_3] : memref<8388608xf32>
          %dq14_3 = arith.subf %vq14_3, %mt3_0 : f32
          %eq14_3 = math.exp %dq14_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_3 = arith.addf %nq14_2, %eq14_3 : f32
          %iq15_0 = arith.addi %qstep_base, %col60 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<8388608xf32>
          %dq15_0 = arith.subf %vq15_0, %mt3_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq15_1 = arith.addi %qstep_base, %col61 : index
          %vq15_1 = memref.load %x[%iq15_1] : memref<8388608xf32>
          %dq15_1 = arith.subf %vq15_1, %mt3_0 : f32
          %eq15_1 = math.exp %dq15_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_1 = arith.addf %nq15_0, %eq15_1 : f32
          %iq15_2 = arith.addi %qstep_base, %col62 : index
          %vq15_2 = memref.load %x[%iq15_2] : memref<8388608xf32>
          %dq15_2 = arith.subf %vq15_2, %mt3_0 : f32
          %eq15_2 = math.exp %dq15_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_2 = arith.addf %nq15_1, %eq15_2 : f32
          %iq15_3 = arith.addi %qstep_base, %col63 : index
          %vq15_3 = memref.load %x[%iq15_3] : memref<8388608xf32>
          %dq15_3 = arith.subf %vq15_3, %mt3_0 : f32
          %eq15_3 = math.exp %dq15_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_3 = arith.addf %nq15_2, %eq15_3 : f32
          scf.yield %nq0_3, %nq1_3, %nq2_3, %nq3_3, %nq4_3, %nq5_3, %nq6_3, %nq7_3, %nq8_3, %nq9_3, %nq10_3, %nq11_3, %nq12_3, %nq13_3, %nq14_3, %nq15_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s8 : f32
        %st0_1 = arith.addf %s1, %s9 : f32
        %st0_2 = arith.addf %s2, %s10 : f32
        %st0_3 = arith.addf %s3, %s11 : f32
        %st0_4 = arith.addf %s4, %s12 : f32
        %st0_5 = arith.addf %s5, %s13 : f32
        %st0_6 = arith.addf %s6, %s14 : f32
        %st0_7 = arith.addf %s7, %s15 : f32
        %st1_0 = arith.addf %st0_0, %st0_4 : f32
        %st1_1 = arith.addf %st0_1, %st0_5 : f32
        %st1_2 = arith.addf %st0_2, %st0_6 : f32
        %st1_3 = arith.addf %st0_3, %st0_7 : f32
        %st2_0 = arith.addf %st1_0, %st1_2 : f32
        %st2_1 = arith.addf %st1_1, %st1_3 : f32
        %st3_0 = arith.addf %st2_0, %st2_1 : f32
        %inverse = arith.divf %unit, %st3_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<8388608xf32>
        %difference = arith.subf %xv, %mt3_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<8388608xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @pool_0(%input: memref<8388608xf32>, %output: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 32 : index
    %width = arith.constant 256 : index
    %plane = arith.constant 8192 : index
    %outputs = arith.constant 2048 : index
    %inner = arith.constant 2048 : index
    %outer_pitch = arith.constant 8192 : index
    %output_width = arith.constant 128 : index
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
          %loaded = memref.load %input[%address] : memref<8388608xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_3(%input: memref<2097152xf32>, %weight: memref<294912xf32>, %output: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 2048 : index
    %batch_stride = arith.constant 262144 : index
    %out_length = arith.constant 2048 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 128 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 16 : index
    %extent_h = arith.constant 16 : index
    %shift_h = arith.constant 15 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 128 : index
    %extent_w = arith.constant 128 : index
    %shift_w = arith.constant 127 : index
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
          %x = memref.load %input[%address] : memref<2097152xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_1(%output: memref<4194304xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2048 = arith.constant 2048 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<4194304xf32>
      %plane = arith.divui %i, %c2048 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<4194304xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 2048 : index
    %chw = arith.constant 524288 : index
    %chunk = arith.constant 64 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 32 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<4194304xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<4194304xf32>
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

  func.func @bn_reduce_shifted_1(%x: memref<4194304xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 2048 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46800000 : f32
    %fdegrees = arith.constant 0x467FFC00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<4194304xf32>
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
    %fcount = arith.constant 0x46800000 : f32
    %fdegrees = arith.constant 0x467FFC00 : f32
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

  func.func @bn_apply_1(%x: memref<4194304xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 2048 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<4194304xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row_3(%x: memref<4194304xf32>, %y: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 128 : index
    %steps = arith.constant 2 : index
    %step_pitch = arith.constant 64 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %col32 = arith.constant 32 : index
    %col33 = arith.constant 33 : index
    %col34 = arith.constant 34 : index
    %col35 = arith.constant 35 : index
    %col36 = arith.constant 36 : index
    %col37 = arith.constant 37 : index
    %col38 = arith.constant 38 : index
    %col39 = arith.constant 39 : index
    %col40 = arith.constant 40 : index
    %col41 = arith.constant 41 : index
    %col42 = arith.constant 42 : index
    %col43 = arith.constant 43 : index
    %col44 = arith.constant 44 : index
    %col45 = arith.constant 45 : index
    %col46 = arith.constant 46 : index
    %col47 = arith.constant 47 : index
    %col48 = arith.constant 48 : index
    %col49 = arith.constant 49 : index
    %col50 = arith.constant 50 : index
    %col51 = arith.constant 51 : index
    %col52 = arith.constant 52 : index
    %col53 = arith.constant 53 : index
    %col54 = arith.constant 54 : index
    %col55 = arith.constant 55 : index
    %col56 = arith.constant 56 : index
    %col57 = arith.constant 57 : index
    %col58 = arith.constant 58 : index
    %col59 = arith.constant 59 : index
    %col60 = arith.constant 60 : index
    %col61 = arith.constant 61 : index
    %col62 = arith.constant 62 : index
    %col63 = arith.constant 63 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<4194304xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<4194304xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip0_2 = arith.addi %pstep_base, %col2 : index
          %vp0_2 = memref.load %x[%ip0_2] : memref<4194304xf32>
          %gtp0_2 = arith.cmpf ogt, %vp0_2, %np0_1 : f32
          %unp0_2 = arith.cmpf uno, %vp0_2, %vp0_2 : f32
          %orp0_2 = arith.select %gtp0_2, %vp0_2, %np0_1 : f32
          %np0_2 = arith.select %unp0_2, %vp0_2, %orp0_2 : f32
          %ip0_3 = arith.addi %pstep_base, %col3 : index
          %vp0_3 = memref.load %x[%ip0_3] : memref<4194304xf32>
          %gtp0_3 = arith.cmpf ogt, %vp0_3, %np0_2 : f32
          %unp0_3 = arith.cmpf uno, %vp0_3, %vp0_3 : f32
          %orp0_3 = arith.select %gtp0_3, %vp0_3, %np0_2 : f32
          %np0_3 = arith.select %unp0_3, %vp0_3, %orp0_3 : f32
          %ip1_0 = arith.addi %pstep_base, %col4 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<4194304xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col5 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<4194304xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip1_2 = arith.addi %pstep_base, %col6 : index
          %vp1_2 = memref.load %x[%ip1_2] : memref<4194304xf32>
          %gtp1_2 = arith.cmpf ogt, %vp1_2, %np1_1 : f32
          %unp1_2 = arith.cmpf uno, %vp1_2, %vp1_2 : f32
          %orp1_2 = arith.select %gtp1_2, %vp1_2, %np1_1 : f32
          %np1_2 = arith.select %unp1_2, %vp1_2, %orp1_2 : f32
          %ip1_3 = arith.addi %pstep_base, %col7 : index
          %vp1_3 = memref.load %x[%ip1_3] : memref<4194304xf32>
          %gtp1_3 = arith.cmpf ogt, %vp1_3, %np1_2 : f32
          %unp1_3 = arith.cmpf uno, %vp1_3, %vp1_3 : f32
          %orp1_3 = arith.select %gtp1_3, %vp1_3, %np1_2 : f32
          %np1_3 = arith.select %unp1_3, %vp1_3, %orp1_3 : f32
          %ip2_0 = arith.addi %pstep_base, %col8 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<4194304xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col9 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<4194304xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip2_2 = arith.addi %pstep_base, %col10 : index
          %vp2_2 = memref.load %x[%ip2_2] : memref<4194304xf32>
          %gtp2_2 = arith.cmpf ogt, %vp2_2, %np2_1 : f32
          %unp2_2 = arith.cmpf uno, %vp2_2, %vp2_2 : f32
          %orp2_2 = arith.select %gtp2_2, %vp2_2, %np2_1 : f32
          %np2_2 = arith.select %unp2_2, %vp2_2, %orp2_2 : f32
          %ip2_3 = arith.addi %pstep_base, %col11 : index
          %vp2_3 = memref.load %x[%ip2_3] : memref<4194304xf32>
          %gtp2_3 = arith.cmpf ogt, %vp2_3, %np2_2 : f32
          %unp2_3 = arith.cmpf uno, %vp2_3, %vp2_3 : f32
          %orp2_3 = arith.select %gtp2_3, %vp2_3, %np2_2 : f32
          %np2_3 = arith.select %unp2_3, %vp2_3, %orp2_3 : f32
          %ip3_0 = arith.addi %pstep_base, %col12 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<4194304xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col13 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<4194304xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip3_2 = arith.addi %pstep_base, %col14 : index
          %vp3_2 = memref.load %x[%ip3_2] : memref<4194304xf32>
          %gtp3_2 = arith.cmpf ogt, %vp3_2, %np3_1 : f32
          %unp3_2 = arith.cmpf uno, %vp3_2, %vp3_2 : f32
          %orp3_2 = arith.select %gtp3_2, %vp3_2, %np3_1 : f32
          %np3_2 = arith.select %unp3_2, %vp3_2, %orp3_2 : f32
          %ip3_3 = arith.addi %pstep_base, %col15 : index
          %vp3_3 = memref.load %x[%ip3_3] : memref<4194304xf32>
          %gtp3_3 = arith.cmpf ogt, %vp3_3, %np3_2 : f32
          %unp3_3 = arith.cmpf uno, %vp3_3, %vp3_3 : f32
          %orp3_3 = arith.select %gtp3_3, %vp3_3, %np3_2 : f32
          %np3_3 = arith.select %unp3_3, %vp3_3, %orp3_3 : f32
          %ip4_0 = arith.addi %pstep_base, %col16 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<4194304xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col17 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<4194304xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip4_2 = arith.addi %pstep_base, %col18 : index
          %vp4_2 = memref.load %x[%ip4_2] : memref<4194304xf32>
          %gtp4_2 = arith.cmpf ogt, %vp4_2, %np4_1 : f32
          %unp4_2 = arith.cmpf uno, %vp4_2, %vp4_2 : f32
          %orp4_2 = arith.select %gtp4_2, %vp4_2, %np4_1 : f32
          %np4_2 = arith.select %unp4_2, %vp4_2, %orp4_2 : f32
          %ip4_3 = arith.addi %pstep_base, %col19 : index
          %vp4_3 = memref.load %x[%ip4_3] : memref<4194304xf32>
          %gtp4_3 = arith.cmpf ogt, %vp4_3, %np4_2 : f32
          %unp4_3 = arith.cmpf uno, %vp4_3, %vp4_3 : f32
          %orp4_3 = arith.select %gtp4_3, %vp4_3, %np4_2 : f32
          %np4_3 = arith.select %unp4_3, %vp4_3, %orp4_3 : f32
          %ip5_0 = arith.addi %pstep_base, %col20 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<4194304xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col21 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<4194304xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip5_2 = arith.addi %pstep_base, %col22 : index
          %vp5_2 = memref.load %x[%ip5_2] : memref<4194304xf32>
          %gtp5_2 = arith.cmpf ogt, %vp5_2, %np5_1 : f32
          %unp5_2 = arith.cmpf uno, %vp5_2, %vp5_2 : f32
          %orp5_2 = arith.select %gtp5_2, %vp5_2, %np5_1 : f32
          %np5_2 = arith.select %unp5_2, %vp5_2, %orp5_2 : f32
          %ip5_3 = arith.addi %pstep_base, %col23 : index
          %vp5_3 = memref.load %x[%ip5_3] : memref<4194304xf32>
          %gtp5_3 = arith.cmpf ogt, %vp5_3, %np5_2 : f32
          %unp5_3 = arith.cmpf uno, %vp5_3, %vp5_3 : f32
          %orp5_3 = arith.select %gtp5_3, %vp5_3, %np5_2 : f32
          %np5_3 = arith.select %unp5_3, %vp5_3, %orp5_3 : f32
          %ip6_0 = arith.addi %pstep_base, %col24 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<4194304xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col25 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<4194304xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip6_2 = arith.addi %pstep_base, %col26 : index
          %vp6_2 = memref.load %x[%ip6_2] : memref<4194304xf32>
          %gtp6_2 = arith.cmpf ogt, %vp6_2, %np6_1 : f32
          %unp6_2 = arith.cmpf uno, %vp6_2, %vp6_2 : f32
          %orp6_2 = arith.select %gtp6_2, %vp6_2, %np6_1 : f32
          %np6_2 = arith.select %unp6_2, %vp6_2, %orp6_2 : f32
          %ip6_3 = arith.addi %pstep_base, %col27 : index
          %vp6_3 = memref.load %x[%ip6_3] : memref<4194304xf32>
          %gtp6_3 = arith.cmpf ogt, %vp6_3, %np6_2 : f32
          %unp6_3 = arith.cmpf uno, %vp6_3, %vp6_3 : f32
          %orp6_3 = arith.select %gtp6_3, %vp6_3, %np6_2 : f32
          %np6_3 = arith.select %unp6_3, %vp6_3, %orp6_3 : f32
          %ip7_0 = arith.addi %pstep_base, %col28 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<4194304xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col29 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<4194304xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip7_2 = arith.addi %pstep_base, %col30 : index
          %vp7_2 = memref.load %x[%ip7_2] : memref<4194304xf32>
          %gtp7_2 = arith.cmpf ogt, %vp7_2, %np7_1 : f32
          %unp7_2 = arith.cmpf uno, %vp7_2, %vp7_2 : f32
          %orp7_2 = arith.select %gtp7_2, %vp7_2, %np7_1 : f32
          %np7_2 = arith.select %unp7_2, %vp7_2, %orp7_2 : f32
          %ip7_3 = arith.addi %pstep_base, %col31 : index
          %vp7_3 = memref.load %x[%ip7_3] : memref<4194304xf32>
          %gtp7_3 = arith.cmpf ogt, %vp7_3, %np7_2 : f32
          %unp7_3 = arith.cmpf uno, %vp7_3, %vp7_3 : f32
          %orp7_3 = arith.select %gtp7_3, %vp7_3, %np7_2 : f32
          %np7_3 = arith.select %unp7_3, %vp7_3, %orp7_3 : f32
          %ip8_0 = arith.addi %pstep_base, %col32 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<4194304xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip8_1 = arith.addi %pstep_base, %col33 : index
          %vp8_1 = memref.load %x[%ip8_1] : memref<4194304xf32>
          %gtp8_1 = arith.cmpf ogt, %vp8_1, %np8_0 : f32
          %unp8_1 = arith.cmpf uno, %vp8_1, %vp8_1 : f32
          %orp8_1 = arith.select %gtp8_1, %vp8_1, %np8_0 : f32
          %np8_1 = arith.select %unp8_1, %vp8_1, %orp8_1 : f32
          %ip8_2 = arith.addi %pstep_base, %col34 : index
          %vp8_2 = memref.load %x[%ip8_2] : memref<4194304xf32>
          %gtp8_2 = arith.cmpf ogt, %vp8_2, %np8_1 : f32
          %unp8_2 = arith.cmpf uno, %vp8_2, %vp8_2 : f32
          %orp8_2 = arith.select %gtp8_2, %vp8_2, %np8_1 : f32
          %np8_2 = arith.select %unp8_2, %vp8_2, %orp8_2 : f32
          %ip8_3 = arith.addi %pstep_base, %col35 : index
          %vp8_3 = memref.load %x[%ip8_3] : memref<4194304xf32>
          %gtp8_3 = arith.cmpf ogt, %vp8_3, %np8_2 : f32
          %unp8_3 = arith.cmpf uno, %vp8_3, %vp8_3 : f32
          %orp8_3 = arith.select %gtp8_3, %vp8_3, %np8_2 : f32
          %np8_3 = arith.select %unp8_3, %vp8_3, %orp8_3 : f32
          %ip9_0 = arith.addi %pstep_base, %col36 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<4194304xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip9_1 = arith.addi %pstep_base, %col37 : index
          %vp9_1 = memref.load %x[%ip9_1] : memref<4194304xf32>
          %gtp9_1 = arith.cmpf ogt, %vp9_1, %np9_0 : f32
          %unp9_1 = arith.cmpf uno, %vp9_1, %vp9_1 : f32
          %orp9_1 = arith.select %gtp9_1, %vp9_1, %np9_0 : f32
          %np9_1 = arith.select %unp9_1, %vp9_1, %orp9_1 : f32
          %ip9_2 = arith.addi %pstep_base, %col38 : index
          %vp9_2 = memref.load %x[%ip9_2] : memref<4194304xf32>
          %gtp9_2 = arith.cmpf ogt, %vp9_2, %np9_1 : f32
          %unp9_2 = arith.cmpf uno, %vp9_2, %vp9_2 : f32
          %orp9_2 = arith.select %gtp9_2, %vp9_2, %np9_1 : f32
          %np9_2 = arith.select %unp9_2, %vp9_2, %orp9_2 : f32
          %ip9_3 = arith.addi %pstep_base, %col39 : index
          %vp9_3 = memref.load %x[%ip9_3] : memref<4194304xf32>
          %gtp9_3 = arith.cmpf ogt, %vp9_3, %np9_2 : f32
          %unp9_3 = arith.cmpf uno, %vp9_3, %vp9_3 : f32
          %orp9_3 = arith.select %gtp9_3, %vp9_3, %np9_2 : f32
          %np9_3 = arith.select %unp9_3, %vp9_3, %orp9_3 : f32
          %ip10_0 = arith.addi %pstep_base, %col40 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<4194304xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip10_1 = arith.addi %pstep_base, %col41 : index
          %vp10_1 = memref.load %x[%ip10_1] : memref<4194304xf32>
          %gtp10_1 = arith.cmpf ogt, %vp10_1, %np10_0 : f32
          %unp10_1 = arith.cmpf uno, %vp10_1, %vp10_1 : f32
          %orp10_1 = arith.select %gtp10_1, %vp10_1, %np10_0 : f32
          %np10_1 = arith.select %unp10_1, %vp10_1, %orp10_1 : f32
          %ip10_2 = arith.addi %pstep_base, %col42 : index
          %vp10_2 = memref.load %x[%ip10_2] : memref<4194304xf32>
          %gtp10_2 = arith.cmpf ogt, %vp10_2, %np10_1 : f32
          %unp10_2 = arith.cmpf uno, %vp10_2, %vp10_2 : f32
          %orp10_2 = arith.select %gtp10_2, %vp10_2, %np10_1 : f32
          %np10_2 = arith.select %unp10_2, %vp10_2, %orp10_2 : f32
          %ip10_3 = arith.addi %pstep_base, %col43 : index
          %vp10_3 = memref.load %x[%ip10_3] : memref<4194304xf32>
          %gtp10_3 = arith.cmpf ogt, %vp10_3, %np10_2 : f32
          %unp10_3 = arith.cmpf uno, %vp10_3, %vp10_3 : f32
          %orp10_3 = arith.select %gtp10_3, %vp10_3, %np10_2 : f32
          %np10_3 = arith.select %unp10_3, %vp10_3, %orp10_3 : f32
          %ip11_0 = arith.addi %pstep_base, %col44 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<4194304xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip11_1 = arith.addi %pstep_base, %col45 : index
          %vp11_1 = memref.load %x[%ip11_1] : memref<4194304xf32>
          %gtp11_1 = arith.cmpf ogt, %vp11_1, %np11_0 : f32
          %unp11_1 = arith.cmpf uno, %vp11_1, %vp11_1 : f32
          %orp11_1 = arith.select %gtp11_1, %vp11_1, %np11_0 : f32
          %np11_1 = arith.select %unp11_1, %vp11_1, %orp11_1 : f32
          %ip11_2 = arith.addi %pstep_base, %col46 : index
          %vp11_2 = memref.load %x[%ip11_2] : memref<4194304xf32>
          %gtp11_2 = arith.cmpf ogt, %vp11_2, %np11_1 : f32
          %unp11_2 = arith.cmpf uno, %vp11_2, %vp11_2 : f32
          %orp11_2 = arith.select %gtp11_2, %vp11_2, %np11_1 : f32
          %np11_2 = arith.select %unp11_2, %vp11_2, %orp11_2 : f32
          %ip11_3 = arith.addi %pstep_base, %col47 : index
          %vp11_3 = memref.load %x[%ip11_3] : memref<4194304xf32>
          %gtp11_3 = arith.cmpf ogt, %vp11_3, %np11_2 : f32
          %unp11_3 = arith.cmpf uno, %vp11_3, %vp11_3 : f32
          %orp11_3 = arith.select %gtp11_3, %vp11_3, %np11_2 : f32
          %np11_3 = arith.select %unp11_3, %vp11_3, %orp11_3 : f32
          %ip12_0 = arith.addi %pstep_base, %col48 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<4194304xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip12_1 = arith.addi %pstep_base, %col49 : index
          %vp12_1 = memref.load %x[%ip12_1] : memref<4194304xf32>
          %gtp12_1 = arith.cmpf ogt, %vp12_1, %np12_0 : f32
          %unp12_1 = arith.cmpf uno, %vp12_1, %vp12_1 : f32
          %orp12_1 = arith.select %gtp12_1, %vp12_1, %np12_0 : f32
          %np12_1 = arith.select %unp12_1, %vp12_1, %orp12_1 : f32
          %ip12_2 = arith.addi %pstep_base, %col50 : index
          %vp12_2 = memref.load %x[%ip12_2] : memref<4194304xf32>
          %gtp12_2 = arith.cmpf ogt, %vp12_2, %np12_1 : f32
          %unp12_2 = arith.cmpf uno, %vp12_2, %vp12_2 : f32
          %orp12_2 = arith.select %gtp12_2, %vp12_2, %np12_1 : f32
          %np12_2 = arith.select %unp12_2, %vp12_2, %orp12_2 : f32
          %ip12_3 = arith.addi %pstep_base, %col51 : index
          %vp12_3 = memref.load %x[%ip12_3] : memref<4194304xf32>
          %gtp12_3 = arith.cmpf ogt, %vp12_3, %np12_2 : f32
          %unp12_3 = arith.cmpf uno, %vp12_3, %vp12_3 : f32
          %orp12_3 = arith.select %gtp12_3, %vp12_3, %np12_2 : f32
          %np12_3 = arith.select %unp12_3, %vp12_3, %orp12_3 : f32
          %ip13_0 = arith.addi %pstep_base, %col52 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<4194304xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip13_1 = arith.addi %pstep_base, %col53 : index
          %vp13_1 = memref.load %x[%ip13_1] : memref<4194304xf32>
          %gtp13_1 = arith.cmpf ogt, %vp13_1, %np13_0 : f32
          %unp13_1 = arith.cmpf uno, %vp13_1, %vp13_1 : f32
          %orp13_1 = arith.select %gtp13_1, %vp13_1, %np13_0 : f32
          %np13_1 = arith.select %unp13_1, %vp13_1, %orp13_1 : f32
          %ip13_2 = arith.addi %pstep_base, %col54 : index
          %vp13_2 = memref.load %x[%ip13_2] : memref<4194304xf32>
          %gtp13_2 = arith.cmpf ogt, %vp13_2, %np13_1 : f32
          %unp13_2 = arith.cmpf uno, %vp13_2, %vp13_2 : f32
          %orp13_2 = arith.select %gtp13_2, %vp13_2, %np13_1 : f32
          %np13_2 = arith.select %unp13_2, %vp13_2, %orp13_2 : f32
          %ip13_3 = arith.addi %pstep_base, %col55 : index
          %vp13_3 = memref.load %x[%ip13_3] : memref<4194304xf32>
          %gtp13_3 = arith.cmpf ogt, %vp13_3, %np13_2 : f32
          %unp13_3 = arith.cmpf uno, %vp13_3, %vp13_3 : f32
          %orp13_3 = arith.select %gtp13_3, %vp13_3, %np13_2 : f32
          %np13_3 = arith.select %unp13_3, %vp13_3, %orp13_3 : f32
          %ip14_0 = arith.addi %pstep_base, %col56 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<4194304xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip14_1 = arith.addi %pstep_base, %col57 : index
          %vp14_1 = memref.load %x[%ip14_1] : memref<4194304xf32>
          %gtp14_1 = arith.cmpf ogt, %vp14_1, %np14_0 : f32
          %unp14_1 = arith.cmpf uno, %vp14_1, %vp14_1 : f32
          %orp14_1 = arith.select %gtp14_1, %vp14_1, %np14_0 : f32
          %np14_1 = arith.select %unp14_1, %vp14_1, %orp14_1 : f32
          %ip14_2 = arith.addi %pstep_base, %col58 : index
          %vp14_2 = memref.load %x[%ip14_2] : memref<4194304xf32>
          %gtp14_2 = arith.cmpf ogt, %vp14_2, %np14_1 : f32
          %unp14_2 = arith.cmpf uno, %vp14_2, %vp14_2 : f32
          %orp14_2 = arith.select %gtp14_2, %vp14_2, %np14_1 : f32
          %np14_2 = arith.select %unp14_2, %vp14_2, %orp14_2 : f32
          %ip14_3 = arith.addi %pstep_base, %col59 : index
          %vp14_3 = memref.load %x[%ip14_3] : memref<4194304xf32>
          %gtp14_3 = arith.cmpf ogt, %vp14_3, %np14_2 : f32
          %unp14_3 = arith.cmpf uno, %vp14_3, %vp14_3 : f32
          %orp14_3 = arith.select %gtp14_3, %vp14_3, %np14_2 : f32
          %np14_3 = arith.select %unp14_3, %vp14_3, %orp14_3 : f32
          %ip15_0 = arith.addi %pstep_base, %col60 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<4194304xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip15_1 = arith.addi %pstep_base, %col61 : index
          %vp15_1 = memref.load %x[%ip15_1] : memref<4194304xf32>
          %gtp15_1 = arith.cmpf ogt, %vp15_1, %np15_0 : f32
          %unp15_1 = arith.cmpf uno, %vp15_1, %vp15_1 : f32
          %orp15_1 = arith.select %gtp15_1, %vp15_1, %np15_0 : f32
          %np15_1 = arith.select %unp15_1, %vp15_1, %orp15_1 : f32
          %ip15_2 = arith.addi %pstep_base, %col62 : index
          %vp15_2 = memref.load %x[%ip15_2] : memref<4194304xf32>
          %gtp15_2 = arith.cmpf ogt, %vp15_2, %np15_1 : f32
          %unp15_2 = arith.cmpf uno, %vp15_2, %vp15_2 : f32
          %orp15_2 = arith.select %gtp15_2, %vp15_2, %np15_1 : f32
          %np15_2 = arith.select %unp15_2, %vp15_2, %orp15_2 : f32
          %ip15_3 = arith.addi %pstep_base, %col63 : index
          %vp15_3 = memref.load %x[%ip15_3] : memref<4194304xf32>
          %gtp15_3 = arith.cmpf ogt, %vp15_3, %np15_2 : f32
          %unp15_3 = arith.cmpf uno, %vp15_3, %vp15_3 : f32
          %orp15_3 = arith.select %gtp15_3, %vp15_3, %np15_2 : f32
          %np15_3 = arith.select %unp15_3, %vp15_3, %orp15_3 : f32
          scf.yield %np0_3, %np1_3, %np2_3, %np3_3, %np4_3, %np5_3, %np6_3, %np7_3, %np8_3, %np9_3, %np10_3, %np11_3, %np12_3, %np13_3, %np14_3, %np15_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m8, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m8, %m8 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m8, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m8, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m9, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m9, %m9 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m9, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m9, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m10, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m10, %m10 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m10, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m10, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m11, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m11, %m11 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m11, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m11, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m12, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m12, %m12 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m12, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m12, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m13, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m13, %m13 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m13, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m13, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m14, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m14, %m14 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m14, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m14, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m15, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m15, %m15 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m15, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m15, %ormt0_7 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_4, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_4, %mt0_4 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_4, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_4, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_5, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_5, %mt0_5 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_5, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_5, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_6, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_6, %mt0_6 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_6, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_6, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_7, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_7, %mt0_7 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_7, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_7, %ormt1_3 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_2, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_2, %mt1_2 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_2, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_2, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_3, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_3, %mt1_3 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_3, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_3, %ormt2_1 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_1, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_1, %mt2_1 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_1, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_1, %ormt3_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<4194304xf32>
          %dq0_0 = arith.subf %vq0_0, %mt3_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<4194304xf32>
          %dq0_1 = arith.subf %vq0_1, %mt3_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq0_2 = arith.addi %qstep_base, %col2 : index
          %vq0_2 = memref.load %x[%iq0_2] : memref<4194304xf32>
          %dq0_2 = arith.subf %vq0_2, %mt3_0 : f32
          %eq0_2 = math.exp %dq0_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_2 = arith.addf %nq0_1, %eq0_2 : f32
          %iq0_3 = arith.addi %qstep_base, %col3 : index
          %vq0_3 = memref.load %x[%iq0_3] : memref<4194304xf32>
          %dq0_3 = arith.subf %vq0_3, %mt3_0 : f32
          %eq0_3 = math.exp %dq0_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_3 = arith.addf %nq0_2, %eq0_3 : f32
          %iq1_0 = arith.addi %qstep_base, %col4 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<4194304xf32>
          %dq1_0 = arith.subf %vq1_0, %mt3_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col5 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<4194304xf32>
          %dq1_1 = arith.subf %vq1_1, %mt3_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq1_2 = arith.addi %qstep_base, %col6 : index
          %vq1_2 = memref.load %x[%iq1_2] : memref<4194304xf32>
          %dq1_2 = arith.subf %vq1_2, %mt3_0 : f32
          %eq1_2 = math.exp %dq1_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_2 = arith.addf %nq1_1, %eq1_2 : f32
          %iq1_3 = arith.addi %qstep_base, %col7 : index
          %vq1_3 = memref.load %x[%iq1_3] : memref<4194304xf32>
          %dq1_3 = arith.subf %vq1_3, %mt3_0 : f32
          %eq1_3 = math.exp %dq1_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_3 = arith.addf %nq1_2, %eq1_3 : f32
          %iq2_0 = arith.addi %qstep_base, %col8 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<4194304xf32>
          %dq2_0 = arith.subf %vq2_0, %mt3_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col9 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<4194304xf32>
          %dq2_1 = arith.subf %vq2_1, %mt3_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq2_2 = arith.addi %qstep_base, %col10 : index
          %vq2_2 = memref.load %x[%iq2_2] : memref<4194304xf32>
          %dq2_2 = arith.subf %vq2_2, %mt3_0 : f32
          %eq2_2 = math.exp %dq2_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_2 = arith.addf %nq2_1, %eq2_2 : f32
          %iq2_3 = arith.addi %qstep_base, %col11 : index
          %vq2_3 = memref.load %x[%iq2_3] : memref<4194304xf32>
          %dq2_3 = arith.subf %vq2_3, %mt3_0 : f32
          %eq2_3 = math.exp %dq2_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_3 = arith.addf %nq2_2, %eq2_3 : f32
          %iq3_0 = arith.addi %qstep_base, %col12 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<4194304xf32>
          %dq3_0 = arith.subf %vq3_0, %mt3_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col13 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<4194304xf32>
          %dq3_1 = arith.subf %vq3_1, %mt3_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq3_2 = arith.addi %qstep_base, %col14 : index
          %vq3_2 = memref.load %x[%iq3_2] : memref<4194304xf32>
          %dq3_2 = arith.subf %vq3_2, %mt3_0 : f32
          %eq3_2 = math.exp %dq3_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_2 = arith.addf %nq3_1, %eq3_2 : f32
          %iq3_3 = arith.addi %qstep_base, %col15 : index
          %vq3_3 = memref.load %x[%iq3_3] : memref<4194304xf32>
          %dq3_3 = arith.subf %vq3_3, %mt3_0 : f32
          %eq3_3 = math.exp %dq3_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_3 = arith.addf %nq3_2, %eq3_3 : f32
          %iq4_0 = arith.addi %qstep_base, %col16 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<4194304xf32>
          %dq4_0 = arith.subf %vq4_0, %mt3_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col17 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<4194304xf32>
          %dq4_1 = arith.subf %vq4_1, %mt3_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq4_2 = arith.addi %qstep_base, %col18 : index
          %vq4_2 = memref.load %x[%iq4_2] : memref<4194304xf32>
          %dq4_2 = arith.subf %vq4_2, %mt3_0 : f32
          %eq4_2 = math.exp %dq4_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_2 = arith.addf %nq4_1, %eq4_2 : f32
          %iq4_3 = arith.addi %qstep_base, %col19 : index
          %vq4_3 = memref.load %x[%iq4_3] : memref<4194304xf32>
          %dq4_3 = arith.subf %vq4_3, %mt3_0 : f32
          %eq4_3 = math.exp %dq4_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_3 = arith.addf %nq4_2, %eq4_3 : f32
          %iq5_0 = arith.addi %qstep_base, %col20 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<4194304xf32>
          %dq5_0 = arith.subf %vq5_0, %mt3_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col21 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<4194304xf32>
          %dq5_1 = arith.subf %vq5_1, %mt3_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq5_2 = arith.addi %qstep_base, %col22 : index
          %vq5_2 = memref.load %x[%iq5_2] : memref<4194304xf32>
          %dq5_2 = arith.subf %vq5_2, %mt3_0 : f32
          %eq5_2 = math.exp %dq5_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_2 = arith.addf %nq5_1, %eq5_2 : f32
          %iq5_3 = arith.addi %qstep_base, %col23 : index
          %vq5_3 = memref.load %x[%iq5_3] : memref<4194304xf32>
          %dq5_3 = arith.subf %vq5_3, %mt3_0 : f32
          %eq5_3 = math.exp %dq5_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_3 = arith.addf %nq5_2, %eq5_3 : f32
          %iq6_0 = arith.addi %qstep_base, %col24 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<4194304xf32>
          %dq6_0 = arith.subf %vq6_0, %mt3_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col25 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<4194304xf32>
          %dq6_1 = arith.subf %vq6_1, %mt3_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq6_2 = arith.addi %qstep_base, %col26 : index
          %vq6_2 = memref.load %x[%iq6_2] : memref<4194304xf32>
          %dq6_2 = arith.subf %vq6_2, %mt3_0 : f32
          %eq6_2 = math.exp %dq6_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_2 = arith.addf %nq6_1, %eq6_2 : f32
          %iq6_3 = arith.addi %qstep_base, %col27 : index
          %vq6_3 = memref.load %x[%iq6_3] : memref<4194304xf32>
          %dq6_3 = arith.subf %vq6_3, %mt3_0 : f32
          %eq6_3 = math.exp %dq6_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_3 = arith.addf %nq6_2, %eq6_3 : f32
          %iq7_0 = arith.addi %qstep_base, %col28 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<4194304xf32>
          %dq7_0 = arith.subf %vq7_0, %mt3_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col29 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<4194304xf32>
          %dq7_1 = arith.subf %vq7_1, %mt3_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq7_2 = arith.addi %qstep_base, %col30 : index
          %vq7_2 = memref.load %x[%iq7_2] : memref<4194304xf32>
          %dq7_2 = arith.subf %vq7_2, %mt3_0 : f32
          %eq7_2 = math.exp %dq7_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_2 = arith.addf %nq7_1, %eq7_2 : f32
          %iq7_3 = arith.addi %qstep_base, %col31 : index
          %vq7_3 = memref.load %x[%iq7_3] : memref<4194304xf32>
          %dq7_3 = arith.subf %vq7_3, %mt3_0 : f32
          %eq7_3 = math.exp %dq7_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_3 = arith.addf %nq7_2, %eq7_3 : f32
          %iq8_0 = arith.addi %qstep_base, %col32 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<4194304xf32>
          %dq8_0 = arith.subf %vq8_0, %mt3_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq8_1 = arith.addi %qstep_base, %col33 : index
          %vq8_1 = memref.load %x[%iq8_1] : memref<4194304xf32>
          %dq8_1 = arith.subf %vq8_1, %mt3_0 : f32
          %eq8_1 = math.exp %dq8_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_1 = arith.addf %nq8_0, %eq8_1 : f32
          %iq8_2 = arith.addi %qstep_base, %col34 : index
          %vq8_2 = memref.load %x[%iq8_2] : memref<4194304xf32>
          %dq8_2 = arith.subf %vq8_2, %mt3_0 : f32
          %eq8_2 = math.exp %dq8_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_2 = arith.addf %nq8_1, %eq8_2 : f32
          %iq8_3 = arith.addi %qstep_base, %col35 : index
          %vq8_3 = memref.load %x[%iq8_3] : memref<4194304xf32>
          %dq8_3 = arith.subf %vq8_3, %mt3_0 : f32
          %eq8_3 = math.exp %dq8_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_3 = arith.addf %nq8_2, %eq8_3 : f32
          %iq9_0 = arith.addi %qstep_base, %col36 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<4194304xf32>
          %dq9_0 = arith.subf %vq9_0, %mt3_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq9_1 = arith.addi %qstep_base, %col37 : index
          %vq9_1 = memref.load %x[%iq9_1] : memref<4194304xf32>
          %dq9_1 = arith.subf %vq9_1, %mt3_0 : f32
          %eq9_1 = math.exp %dq9_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_1 = arith.addf %nq9_0, %eq9_1 : f32
          %iq9_2 = arith.addi %qstep_base, %col38 : index
          %vq9_2 = memref.load %x[%iq9_2] : memref<4194304xf32>
          %dq9_2 = arith.subf %vq9_2, %mt3_0 : f32
          %eq9_2 = math.exp %dq9_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_2 = arith.addf %nq9_1, %eq9_2 : f32
          %iq9_3 = arith.addi %qstep_base, %col39 : index
          %vq9_3 = memref.load %x[%iq9_3] : memref<4194304xf32>
          %dq9_3 = arith.subf %vq9_3, %mt3_0 : f32
          %eq9_3 = math.exp %dq9_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_3 = arith.addf %nq9_2, %eq9_3 : f32
          %iq10_0 = arith.addi %qstep_base, %col40 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<4194304xf32>
          %dq10_0 = arith.subf %vq10_0, %mt3_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq10_1 = arith.addi %qstep_base, %col41 : index
          %vq10_1 = memref.load %x[%iq10_1] : memref<4194304xf32>
          %dq10_1 = arith.subf %vq10_1, %mt3_0 : f32
          %eq10_1 = math.exp %dq10_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_1 = arith.addf %nq10_0, %eq10_1 : f32
          %iq10_2 = arith.addi %qstep_base, %col42 : index
          %vq10_2 = memref.load %x[%iq10_2] : memref<4194304xf32>
          %dq10_2 = arith.subf %vq10_2, %mt3_0 : f32
          %eq10_2 = math.exp %dq10_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_2 = arith.addf %nq10_1, %eq10_2 : f32
          %iq10_3 = arith.addi %qstep_base, %col43 : index
          %vq10_3 = memref.load %x[%iq10_3] : memref<4194304xf32>
          %dq10_3 = arith.subf %vq10_3, %mt3_0 : f32
          %eq10_3 = math.exp %dq10_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_3 = arith.addf %nq10_2, %eq10_3 : f32
          %iq11_0 = arith.addi %qstep_base, %col44 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<4194304xf32>
          %dq11_0 = arith.subf %vq11_0, %mt3_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq11_1 = arith.addi %qstep_base, %col45 : index
          %vq11_1 = memref.load %x[%iq11_1] : memref<4194304xf32>
          %dq11_1 = arith.subf %vq11_1, %mt3_0 : f32
          %eq11_1 = math.exp %dq11_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_1 = arith.addf %nq11_0, %eq11_1 : f32
          %iq11_2 = arith.addi %qstep_base, %col46 : index
          %vq11_2 = memref.load %x[%iq11_2] : memref<4194304xf32>
          %dq11_2 = arith.subf %vq11_2, %mt3_0 : f32
          %eq11_2 = math.exp %dq11_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_2 = arith.addf %nq11_1, %eq11_2 : f32
          %iq11_3 = arith.addi %qstep_base, %col47 : index
          %vq11_3 = memref.load %x[%iq11_3] : memref<4194304xf32>
          %dq11_3 = arith.subf %vq11_3, %mt3_0 : f32
          %eq11_3 = math.exp %dq11_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_3 = arith.addf %nq11_2, %eq11_3 : f32
          %iq12_0 = arith.addi %qstep_base, %col48 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<4194304xf32>
          %dq12_0 = arith.subf %vq12_0, %mt3_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq12_1 = arith.addi %qstep_base, %col49 : index
          %vq12_1 = memref.load %x[%iq12_1] : memref<4194304xf32>
          %dq12_1 = arith.subf %vq12_1, %mt3_0 : f32
          %eq12_1 = math.exp %dq12_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_1 = arith.addf %nq12_0, %eq12_1 : f32
          %iq12_2 = arith.addi %qstep_base, %col50 : index
          %vq12_2 = memref.load %x[%iq12_2] : memref<4194304xf32>
          %dq12_2 = arith.subf %vq12_2, %mt3_0 : f32
          %eq12_2 = math.exp %dq12_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_2 = arith.addf %nq12_1, %eq12_2 : f32
          %iq12_3 = arith.addi %qstep_base, %col51 : index
          %vq12_3 = memref.load %x[%iq12_3] : memref<4194304xf32>
          %dq12_3 = arith.subf %vq12_3, %mt3_0 : f32
          %eq12_3 = math.exp %dq12_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_3 = arith.addf %nq12_2, %eq12_3 : f32
          %iq13_0 = arith.addi %qstep_base, %col52 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<4194304xf32>
          %dq13_0 = arith.subf %vq13_0, %mt3_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq13_1 = arith.addi %qstep_base, %col53 : index
          %vq13_1 = memref.load %x[%iq13_1] : memref<4194304xf32>
          %dq13_1 = arith.subf %vq13_1, %mt3_0 : f32
          %eq13_1 = math.exp %dq13_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_1 = arith.addf %nq13_0, %eq13_1 : f32
          %iq13_2 = arith.addi %qstep_base, %col54 : index
          %vq13_2 = memref.load %x[%iq13_2] : memref<4194304xf32>
          %dq13_2 = arith.subf %vq13_2, %mt3_0 : f32
          %eq13_2 = math.exp %dq13_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_2 = arith.addf %nq13_1, %eq13_2 : f32
          %iq13_3 = arith.addi %qstep_base, %col55 : index
          %vq13_3 = memref.load %x[%iq13_3] : memref<4194304xf32>
          %dq13_3 = arith.subf %vq13_3, %mt3_0 : f32
          %eq13_3 = math.exp %dq13_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_3 = arith.addf %nq13_2, %eq13_3 : f32
          %iq14_0 = arith.addi %qstep_base, %col56 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<4194304xf32>
          %dq14_0 = arith.subf %vq14_0, %mt3_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq14_1 = arith.addi %qstep_base, %col57 : index
          %vq14_1 = memref.load %x[%iq14_1] : memref<4194304xf32>
          %dq14_1 = arith.subf %vq14_1, %mt3_0 : f32
          %eq14_1 = math.exp %dq14_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_1 = arith.addf %nq14_0, %eq14_1 : f32
          %iq14_2 = arith.addi %qstep_base, %col58 : index
          %vq14_2 = memref.load %x[%iq14_2] : memref<4194304xf32>
          %dq14_2 = arith.subf %vq14_2, %mt3_0 : f32
          %eq14_2 = math.exp %dq14_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_2 = arith.addf %nq14_1, %eq14_2 : f32
          %iq14_3 = arith.addi %qstep_base, %col59 : index
          %vq14_3 = memref.load %x[%iq14_3] : memref<4194304xf32>
          %dq14_3 = arith.subf %vq14_3, %mt3_0 : f32
          %eq14_3 = math.exp %dq14_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_3 = arith.addf %nq14_2, %eq14_3 : f32
          %iq15_0 = arith.addi %qstep_base, %col60 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<4194304xf32>
          %dq15_0 = arith.subf %vq15_0, %mt3_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq15_1 = arith.addi %qstep_base, %col61 : index
          %vq15_1 = memref.load %x[%iq15_1] : memref<4194304xf32>
          %dq15_1 = arith.subf %vq15_1, %mt3_0 : f32
          %eq15_1 = math.exp %dq15_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_1 = arith.addf %nq15_0, %eq15_1 : f32
          %iq15_2 = arith.addi %qstep_base, %col62 : index
          %vq15_2 = memref.load %x[%iq15_2] : memref<4194304xf32>
          %dq15_2 = arith.subf %vq15_2, %mt3_0 : f32
          %eq15_2 = math.exp %dq15_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_2 = arith.addf %nq15_1, %eq15_2 : f32
          %iq15_3 = arith.addi %qstep_base, %col63 : index
          %vq15_3 = memref.load %x[%iq15_3] : memref<4194304xf32>
          %dq15_3 = arith.subf %vq15_3, %mt3_0 : f32
          %eq15_3 = math.exp %dq15_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_3 = arith.addf %nq15_2, %eq15_3 : f32
          scf.yield %nq0_3, %nq1_3, %nq2_3, %nq3_3, %nq4_3, %nq5_3, %nq6_3, %nq7_3, %nq8_3, %nq9_3, %nq10_3, %nq11_3, %nq12_3, %nq13_3, %nq14_3, %nq15_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s8 : f32
        %st0_1 = arith.addf %s1, %s9 : f32
        %st0_2 = arith.addf %s2, %s10 : f32
        %st0_3 = arith.addf %s3, %s11 : f32
        %st0_4 = arith.addf %s4, %s12 : f32
        %st0_5 = arith.addf %s5, %s13 : f32
        %st0_6 = arith.addf %s6, %s14 : f32
        %st0_7 = arith.addf %s7, %s15 : f32
        %st1_0 = arith.addf %st0_0, %st0_4 : f32
        %st1_1 = arith.addf %st0_1, %st0_5 : f32
        %st1_2 = arith.addf %st0_2, %st0_6 : f32
        %st1_3 = arith.addf %st0_3, %st0_7 : f32
        %st2_0 = arith.addf %st1_0, %st1_2 : f32
        %st2_1 = arith.addf %st1_1, %st1_3 : f32
        %st3_0 = arith.addf %st2_0, %st2_1 : f32
        %inverse = arith.divf %unit, %st3_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<4194304xf32>
        %difference = arith.subf %xv, %mt3_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<4194304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @to_nhwc(%input: memref<4194304xf32>, %nhwc: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 2048 : index
    %bstride = arith.constant 524288 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 256 : index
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
          %x = memref.load %input[%addr] : memref<4194304xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col(%x: memref<4194304xf32>, %col: memref<37748736xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c128 = arith.constant 128 : index
    %c16 = arith.constant 16 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c17 = arith.constant 17 : index
    %c15 = arith.constant 15 : index
    %c129 = arith.constant 129 : index
    %c127 = arith.constant 127 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c64 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c128 : index
      %r3 = arith.divui %r2, %c128 : index
      %oy = arith.remui %r3, %c16 : index
      %nb_raw = arith.divui %r3, %c16 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c17 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c15 : index
      %iy = arith.remui %sy, %c16 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c129 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c127 : index
      %ix = arith.remui %sx, %c128 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c16 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c128 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c256 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<4194304xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<37748736xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc(%w: memref<589824xf32>, %out: memref<589824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c9 = arith.constant 9 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c64 : index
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

  func.func @conv_nhwc_gemm(%a: memref<37748736xf32>, %b: memref<589824xf32>, %c: memref<4194304xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 2304 : index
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
          %av = memref.load %a[%a_index] : memref<37748736xf32>
          %bv = memref.load %b[%b_index] : memref<589824xf32>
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
        %e_b = memref.load %bias[%column] : memref<256xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<4194304xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 2048 : index
    %chw = arith.constant 524288 : index
    %channels = arith.constant 256 : index
    %d = arith.constant 16384 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46800000 : f32
    %fdegrees = arith.constant 0x467FFC00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<4194304xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<4194304xf32>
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

  func.func @bn_apply_2(%x: memref<4194304xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 2048 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<4194304xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<4194304xf32>, %dst: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 2048 : index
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
      %v = memref.load %src[%s_idx] : memref<4194304xf32>
      memref.store %v, %dst[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row_4(%x: memref<4194304xf32>, %y: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 128 : index
    %steps = arith.constant 4 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<4194304xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<4194304xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip1_0 = arith.addi %pstep_base, %col2 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<4194304xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col3 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<4194304xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip2_0 = arith.addi %pstep_base, %col4 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<4194304xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col5 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<4194304xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip3_0 = arith.addi %pstep_base, %col6 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<4194304xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col7 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<4194304xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip4_0 = arith.addi %pstep_base, %col8 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<4194304xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col9 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<4194304xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip5_0 = arith.addi %pstep_base, %col10 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<4194304xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col11 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<4194304xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip6_0 = arith.addi %pstep_base, %col12 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<4194304xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col13 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<4194304xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip7_0 = arith.addi %pstep_base, %col14 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<4194304xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col15 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<4194304xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip8_0 = arith.addi %pstep_base, %col16 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<4194304xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip8_1 = arith.addi %pstep_base, %col17 : index
          %vp8_1 = memref.load %x[%ip8_1] : memref<4194304xf32>
          %gtp8_1 = arith.cmpf ogt, %vp8_1, %np8_0 : f32
          %unp8_1 = arith.cmpf uno, %vp8_1, %vp8_1 : f32
          %orp8_1 = arith.select %gtp8_1, %vp8_1, %np8_0 : f32
          %np8_1 = arith.select %unp8_1, %vp8_1, %orp8_1 : f32
          %ip9_0 = arith.addi %pstep_base, %col18 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<4194304xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip9_1 = arith.addi %pstep_base, %col19 : index
          %vp9_1 = memref.load %x[%ip9_1] : memref<4194304xf32>
          %gtp9_1 = arith.cmpf ogt, %vp9_1, %np9_0 : f32
          %unp9_1 = arith.cmpf uno, %vp9_1, %vp9_1 : f32
          %orp9_1 = arith.select %gtp9_1, %vp9_1, %np9_0 : f32
          %np9_1 = arith.select %unp9_1, %vp9_1, %orp9_1 : f32
          %ip10_0 = arith.addi %pstep_base, %col20 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<4194304xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip10_1 = arith.addi %pstep_base, %col21 : index
          %vp10_1 = memref.load %x[%ip10_1] : memref<4194304xf32>
          %gtp10_1 = arith.cmpf ogt, %vp10_1, %np10_0 : f32
          %unp10_1 = arith.cmpf uno, %vp10_1, %vp10_1 : f32
          %orp10_1 = arith.select %gtp10_1, %vp10_1, %np10_0 : f32
          %np10_1 = arith.select %unp10_1, %vp10_1, %orp10_1 : f32
          %ip11_0 = arith.addi %pstep_base, %col22 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<4194304xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip11_1 = arith.addi %pstep_base, %col23 : index
          %vp11_1 = memref.load %x[%ip11_1] : memref<4194304xf32>
          %gtp11_1 = arith.cmpf ogt, %vp11_1, %np11_0 : f32
          %unp11_1 = arith.cmpf uno, %vp11_1, %vp11_1 : f32
          %orp11_1 = arith.select %gtp11_1, %vp11_1, %np11_0 : f32
          %np11_1 = arith.select %unp11_1, %vp11_1, %orp11_1 : f32
          %ip12_0 = arith.addi %pstep_base, %col24 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<4194304xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip12_1 = arith.addi %pstep_base, %col25 : index
          %vp12_1 = memref.load %x[%ip12_1] : memref<4194304xf32>
          %gtp12_1 = arith.cmpf ogt, %vp12_1, %np12_0 : f32
          %unp12_1 = arith.cmpf uno, %vp12_1, %vp12_1 : f32
          %orp12_1 = arith.select %gtp12_1, %vp12_1, %np12_0 : f32
          %np12_1 = arith.select %unp12_1, %vp12_1, %orp12_1 : f32
          %ip13_0 = arith.addi %pstep_base, %col26 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<4194304xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip13_1 = arith.addi %pstep_base, %col27 : index
          %vp13_1 = memref.load %x[%ip13_1] : memref<4194304xf32>
          %gtp13_1 = arith.cmpf ogt, %vp13_1, %np13_0 : f32
          %unp13_1 = arith.cmpf uno, %vp13_1, %vp13_1 : f32
          %orp13_1 = arith.select %gtp13_1, %vp13_1, %np13_0 : f32
          %np13_1 = arith.select %unp13_1, %vp13_1, %orp13_1 : f32
          %ip14_0 = arith.addi %pstep_base, %col28 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<4194304xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip14_1 = arith.addi %pstep_base, %col29 : index
          %vp14_1 = memref.load %x[%ip14_1] : memref<4194304xf32>
          %gtp14_1 = arith.cmpf ogt, %vp14_1, %np14_0 : f32
          %unp14_1 = arith.cmpf uno, %vp14_1, %vp14_1 : f32
          %orp14_1 = arith.select %gtp14_1, %vp14_1, %np14_0 : f32
          %np14_1 = arith.select %unp14_1, %vp14_1, %orp14_1 : f32
          %ip15_0 = arith.addi %pstep_base, %col30 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<4194304xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip15_1 = arith.addi %pstep_base, %col31 : index
          %vp15_1 = memref.load %x[%ip15_1] : memref<4194304xf32>
          %gtp15_1 = arith.cmpf ogt, %vp15_1, %np15_0 : f32
          %unp15_1 = arith.cmpf uno, %vp15_1, %vp15_1 : f32
          %orp15_1 = arith.select %gtp15_1, %vp15_1, %np15_0 : f32
          %np15_1 = arith.select %unp15_1, %vp15_1, %orp15_1 : f32
          scf.yield %np0_1, %np1_1, %np2_1, %np3_1, %np4_1, %np5_1, %np6_1, %np7_1, %np8_1, %np9_1, %np10_1, %np11_1, %np12_1, %np13_1, %np14_1, %np15_1 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m8, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m8, %m8 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m8, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m8, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m9, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m9, %m9 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m9, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m9, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m10, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m10, %m10 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m10, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m10, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m11, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m11, %m11 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m11, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m11, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m12, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m12, %m12 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m12, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m12, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m13, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m13, %m13 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m13, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m13, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m14, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m14, %m14 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m14, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m14, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m15, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m15, %m15 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m15, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m15, %ormt0_7 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_4, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_4, %mt0_4 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_4, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_4, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_5, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_5, %mt0_5 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_5, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_5, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_6, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_6, %mt0_6 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_6, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_6, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_7, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_7, %mt0_7 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_7, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_7, %ormt1_3 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_2, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_2, %mt1_2 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_2, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_2, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_3, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_3, %mt1_3 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_3, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_3, %ormt2_1 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_1, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_1, %mt2_1 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_1, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_1, %ormt3_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<4194304xf32>
          %dq0_0 = arith.subf %vq0_0, %mt3_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<4194304xf32>
          %dq0_1 = arith.subf %vq0_1, %mt3_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq1_0 = arith.addi %qstep_base, %col2 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<4194304xf32>
          %dq1_0 = arith.subf %vq1_0, %mt3_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col3 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<4194304xf32>
          %dq1_1 = arith.subf %vq1_1, %mt3_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq2_0 = arith.addi %qstep_base, %col4 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<4194304xf32>
          %dq2_0 = arith.subf %vq2_0, %mt3_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col5 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<4194304xf32>
          %dq2_1 = arith.subf %vq2_1, %mt3_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq3_0 = arith.addi %qstep_base, %col6 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<4194304xf32>
          %dq3_0 = arith.subf %vq3_0, %mt3_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col7 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<4194304xf32>
          %dq3_1 = arith.subf %vq3_1, %mt3_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq4_0 = arith.addi %qstep_base, %col8 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<4194304xf32>
          %dq4_0 = arith.subf %vq4_0, %mt3_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col9 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<4194304xf32>
          %dq4_1 = arith.subf %vq4_1, %mt3_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq5_0 = arith.addi %qstep_base, %col10 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<4194304xf32>
          %dq5_0 = arith.subf %vq5_0, %mt3_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col11 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<4194304xf32>
          %dq5_1 = arith.subf %vq5_1, %mt3_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq6_0 = arith.addi %qstep_base, %col12 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<4194304xf32>
          %dq6_0 = arith.subf %vq6_0, %mt3_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col13 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<4194304xf32>
          %dq6_1 = arith.subf %vq6_1, %mt3_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq7_0 = arith.addi %qstep_base, %col14 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<4194304xf32>
          %dq7_0 = arith.subf %vq7_0, %mt3_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col15 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<4194304xf32>
          %dq7_1 = arith.subf %vq7_1, %mt3_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq8_0 = arith.addi %qstep_base, %col16 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<4194304xf32>
          %dq8_0 = arith.subf %vq8_0, %mt3_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq8_1 = arith.addi %qstep_base, %col17 : index
          %vq8_1 = memref.load %x[%iq8_1] : memref<4194304xf32>
          %dq8_1 = arith.subf %vq8_1, %mt3_0 : f32
          %eq8_1 = math.exp %dq8_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_1 = arith.addf %nq8_0, %eq8_1 : f32
          %iq9_0 = arith.addi %qstep_base, %col18 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<4194304xf32>
          %dq9_0 = arith.subf %vq9_0, %mt3_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq9_1 = arith.addi %qstep_base, %col19 : index
          %vq9_1 = memref.load %x[%iq9_1] : memref<4194304xf32>
          %dq9_1 = arith.subf %vq9_1, %mt3_0 : f32
          %eq9_1 = math.exp %dq9_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_1 = arith.addf %nq9_0, %eq9_1 : f32
          %iq10_0 = arith.addi %qstep_base, %col20 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<4194304xf32>
          %dq10_0 = arith.subf %vq10_0, %mt3_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq10_1 = arith.addi %qstep_base, %col21 : index
          %vq10_1 = memref.load %x[%iq10_1] : memref<4194304xf32>
          %dq10_1 = arith.subf %vq10_1, %mt3_0 : f32
          %eq10_1 = math.exp %dq10_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_1 = arith.addf %nq10_0, %eq10_1 : f32
          %iq11_0 = arith.addi %qstep_base, %col22 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<4194304xf32>
          %dq11_0 = arith.subf %vq11_0, %mt3_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq11_1 = arith.addi %qstep_base, %col23 : index
          %vq11_1 = memref.load %x[%iq11_1] : memref<4194304xf32>
          %dq11_1 = arith.subf %vq11_1, %mt3_0 : f32
          %eq11_1 = math.exp %dq11_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_1 = arith.addf %nq11_0, %eq11_1 : f32
          %iq12_0 = arith.addi %qstep_base, %col24 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<4194304xf32>
          %dq12_0 = arith.subf %vq12_0, %mt3_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq12_1 = arith.addi %qstep_base, %col25 : index
          %vq12_1 = memref.load %x[%iq12_1] : memref<4194304xf32>
          %dq12_1 = arith.subf %vq12_1, %mt3_0 : f32
          %eq12_1 = math.exp %dq12_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_1 = arith.addf %nq12_0, %eq12_1 : f32
          %iq13_0 = arith.addi %qstep_base, %col26 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<4194304xf32>
          %dq13_0 = arith.subf %vq13_0, %mt3_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq13_1 = arith.addi %qstep_base, %col27 : index
          %vq13_1 = memref.load %x[%iq13_1] : memref<4194304xf32>
          %dq13_1 = arith.subf %vq13_1, %mt3_0 : f32
          %eq13_1 = math.exp %dq13_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_1 = arith.addf %nq13_0, %eq13_1 : f32
          %iq14_0 = arith.addi %qstep_base, %col28 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<4194304xf32>
          %dq14_0 = arith.subf %vq14_0, %mt3_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq14_1 = arith.addi %qstep_base, %col29 : index
          %vq14_1 = memref.load %x[%iq14_1] : memref<4194304xf32>
          %dq14_1 = arith.subf %vq14_1, %mt3_0 : f32
          %eq14_1 = math.exp %dq14_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_1 = arith.addf %nq14_0, %eq14_1 : f32
          %iq15_0 = arith.addi %qstep_base, %col30 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<4194304xf32>
          %dq15_0 = arith.subf %vq15_0, %mt3_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq15_1 = arith.addi %qstep_base, %col31 : index
          %vq15_1 = memref.load %x[%iq15_1] : memref<4194304xf32>
          %dq15_1 = arith.subf %vq15_1, %mt3_0 : f32
          %eq15_1 = math.exp %dq15_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_1 = arith.addf %nq15_0, %eq15_1 : f32
          scf.yield %nq0_1, %nq1_1, %nq2_1, %nq3_1, %nq4_1, %nq5_1, %nq6_1, %nq7_1, %nq8_1, %nq9_1, %nq10_1, %nq11_1, %nq12_1, %nq13_1, %nq14_1, %nq15_1 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s8 : f32
        %st0_1 = arith.addf %s1, %s9 : f32
        %st0_2 = arith.addf %s2, %s10 : f32
        %st0_3 = arith.addf %s3, %s11 : f32
        %st0_4 = arith.addf %s4, %s12 : f32
        %st0_5 = arith.addf %s5, %s13 : f32
        %st0_6 = arith.addf %s6, %s14 : f32
        %st0_7 = arith.addf %s7, %s15 : f32
        %st1_0 = arith.addf %st0_0, %st0_4 : f32
        %st1_1 = arith.addf %st0_1, %st0_5 : f32
        %st1_2 = arith.addf %st0_2, %st0_6 : f32
        %st1_3 = arith.addf %st0_3, %st0_7 : f32
        %st2_0 = arith.addf %st1_0, %st1_2 : f32
        %st2_1 = arith.addf %st1_1, %st1_3 : f32
        %st3_0 = arith.addf %st2_0, %st2_1 : f32
        %inverse = arith.divf %unit, %st3_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<4194304xf32>
        %difference = arith.subf %xv, %mt3_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<4194304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @pool_1(%input: memref<4194304xf32>, %output: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 16 : index
    %width = arith.constant 128 : index
    %plane = arith.constant 2048 : index
    %outputs = arith.constant 512 : index
    %inner = arith.constant 512 : index
    %outer_pitch = arith.constant 2048 : index
    %output_width = arith.constant 64 : index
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
          %loaded = memref.load %input[%address] : memref<4194304xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<1048576xf32>, %nhwc: memref<1048576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 512 : index
    %bstride = arith.constant 131072 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 256 : index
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
          %x = memref.load %input[%addr] : memref<1048576xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_0(%x: memref<1048576xf32>, %col: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c7 = arith.constant 7 : index
    %c65 = arith.constant 65 : index
    %c63 = arith.constant 63 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c64 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c64 : index
      %r3 = arith.divui %r2, %c64 : index
      %oy = arith.remui %r3, %c8 : index
      %nb_raw = arith.divui %r3, %c8 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c9 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c7 : index
      %iy = arith.remui %sy, %c8 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c65 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c63 : index
      %ix = arith.remui %sx, %c64 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c8 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c64 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c256 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<1048576xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<9437184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_0(%w: memref<1179648xf32>, %out: memref<1179648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c9 = arith.constant 9 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c64 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c256 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<1179648xf32>
      memref.store %wl, %out[%i] : memref<1179648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<9437184xf32>, %b: memref<1179648xf32>, %c: memref<6291456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 2304 : index
    %rb = arith.constant 4096 : index
    %sb = arith.constant 768 : index
    %sa = arith.constant 768 : index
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
          %av = memref.load %a[%a_index] : memref<9437184xf32>
          %bv = memref.load %b[%b_index] : memref<1179648xf32>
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
        memref.store %dot, %c[%c_index] : memref<6291456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<6291456xf32>, %bias: memref<512xf32>, %out: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c2097152 = arith.constant 2097152 : index
    %c4194304 = arith.constant 4194304 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %v0 = memref.load %w[%i] : memref<6291456xf32>
      %q1 = arith.addi %i, %c2097152 : index
      %v1 = memref.load %w[%q1] : memref<6291456xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c4194304 : index
      %v2 = memref.load %w[%q2] : memref<6291456xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %bv = memref.load %bias[%c] : memref<512xf32>
      %biased = arith.addf %s2, %bv : f32
      memref.store %biased, %out[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_0(%x: memref<2097152xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 512 : index
    %chw = arith.constant 262144 : index
    %channels = arith.constant 512 : index
    %d = arith.constant 4096 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45800000 : f32
    %fdegrees = arith.constant 0x457FF000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<2097152xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<2097152xf32>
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

  func.func @bn_apply_3(%x: memref<2097152xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 512 : index
    %channels = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<2097152xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw_0(%src: memref<2097152xf32>, %dst: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 512 : index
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
      %v = memref.load %src[%s_idx] : memref<2097152xf32>
      memref.store %v, %dst[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row_5(%x: memref<2097152xf32>, %y: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %steps = arith.constant 2 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<2097152xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<2097152xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip1_0 = arith.addi %pstep_base, %col2 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<2097152xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col3 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<2097152xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip2_0 = arith.addi %pstep_base, %col4 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<2097152xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col5 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<2097152xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip3_0 = arith.addi %pstep_base, %col6 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<2097152xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col7 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<2097152xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip4_0 = arith.addi %pstep_base, %col8 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<2097152xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col9 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<2097152xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip5_0 = arith.addi %pstep_base, %col10 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<2097152xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col11 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<2097152xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip6_0 = arith.addi %pstep_base, %col12 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<2097152xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col13 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<2097152xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip7_0 = arith.addi %pstep_base, %col14 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<2097152xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col15 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<2097152xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip8_0 = arith.addi %pstep_base, %col16 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<2097152xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip8_1 = arith.addi %pstep_base, %col17 : index
          %vp8_1 = memref.load %x[%ip8_1] : memref<2097152xf32>
          %gtp8_1 = arith.cmpf ogt, %vp8_1, %np8_0 : f32
          %unp8_1 = arith.cmpf uno, %vp8_1, %vp8_1 : f32
          %orp8_1 = arith.select %gtp8_1, %vp8_1, %np8_0 : f32
          %np8_1 = arith.select %unp8_1, %vp8_1, %orp8_1 : f32
          %ip9_0 = arith.addi %pstep_base, %col18 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<2097152xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip9_1 = arith.addi %pstep_base, %col19 : index
          %vp9_1 = memref.load %x[%ip9_1] : memref<2097152xf32>
          %gtp9_1 = arith.cmpf ogt, %vp9_1, %np9_0 : f32
          %unp9_1 = arith.cmpf uno, %vp9_1, %vp9_1 : f32
          %orp9_1 = arith.select %gtp9_1, %vp9_1, %np9_0 : f32
          %np9_1 = arith.select %unp9_1, %vp9_1, %orp9_1 : f32
          %ip10_0 = arith.addi %pstep_base, %col20 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<2097152xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip10_1 = arith.addi %pstep_base, %col21 : index
          %vp10_1 = memref.load %x[%ip10_1] : memref<2097152xf32>
          %gtp10_1 = arith.cmpf ogt, %vp10_1, %np10_0 : f32
          %unp10_1 = arith.cmpf uno, %vp10_1, %vp10_1 : f32
          %orp10_1 = arith.select %gtp10_1, %vp10_1, %np10_0 : f32
          %np10_1 = arith.select %unp10_1, %vp10_1, %orp10_1 : f32
          %ip11_0 = arith.addi %pstep_base, %col22 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<2097152xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip11_1 = arith.addi %pstep_base, %col23 : index
          %vp11_1 = memref.load %x[%ip11_1] : memref<2097152xf32>
          %gtp11_1 = arith.cmpf ogt, %vp11_1, %np11_0 : f32
          %unp11_1 = arith.cmpf uno, %vp11_1, %vp11_1 : f32
          %orp11_1 = arith.select %gtp11_1, %vp11_1, %np11_0 : f32
          %np11_1 = arith.select %unp11_1, %vp11_1, %orp11_1 : f32
          %ip12_0 = arith.addi %pstep_base, %col24 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<2097152xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip12_1 = arith.addi %pstep_base, %col25 : index
          %vp12_1 = memref.load %x[%ip12_1] : memref<2097152xf32>
          %gtp12_1 = arith.cmpf ogt, %vp12_1, %np12_0 : f32
          %unp12_1 = arith.cmpf uno, %vp12_1, %vp12_1 : f32
          %orp12_1 = arith.select %gtp12_1, %vp12_1, %np12_0 : f32
          %np12_1 = arith.select %unp12_1, %vp12_1, %orp12_1 : f32
          %ip13_0 = arith.addi %pstep_base, %col26 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<2097152xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip13_1 = arith.addi %pstep_base, %col27 : index
          %vp13_1 = memref.load %x[%ip13_1] : memref<2097152xf32>
          %gtp13_1 = arith.cmpf ogt, %vp13_1, %np13_0 : f32
          %unp13_1 = arith.cmpf uno, %vp13_1, %vp13_1 : f32
          %orp13_1 = arith.select %gtp13_1, %vp13_1, %np13_0 : f32
          %np13_1 = arith.select %unp13_1, %vp13_1, %orp13_1 : f32
          %ip14_0 = arith.addi %pstep_base, %col28 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<2097152xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip14_1 = arith.addi %pstep_base, %col29 : index
          %vp14_1 = memref.load %x[%ip14_1] : memref<2097152xf32>
          %gtp14_1 = arith.cmpf ogt, %vp14_1, %np14_0 : f32
          %unp14_1 = arith.cmpf uno, %vp14_1, %vp14_1 : f32
          %orp14_1 = arith.select %gtp14_1, %vp14_1, %np14_0 : f32
          %np14_1 = arith.select %unp14_1, %vp14_1, %orp14_1 : f32
          %ip15_0 = arith.addi %pstep_base, %col30 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<2097152xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip15_1 = arith.addi %pstep_base, %col31 : index
          %vp15_1 = memref.load %x[%ip15_1] : memref<2097152xf32>
          %gtp15_1 = arith.cmpf ogt, %vp15_1, %np15_0 : f32
          %unp15_1 = arith.cmpf uno, %vp15_1, %vp15_1 : f32
          %orp15_1 = arith.select %gtp15_1, %vp15_1, %np15_0 : f32
          %np15_1 = arith.select %unp15_1, %vp15_1, %orp15_1 : f32
          scf.yield %np0_1, %np1_1, %np2_1, %np3_1, %np4_1, %np5_1, %np6_1, %np7_1, %np8_1, %np9_1, %np10_1, %np11_1, %np12_1, %np13_1, %np14_1, %np15_1 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m8, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m8, %m8 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m8, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m8, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m9, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m9, %m9 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m9, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m9, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m10, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m10, %m10 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m10, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m10, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m11, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m11, %m11 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m11, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m11, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m12, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m12, %m12 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m12, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m12, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m13, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m13, %m13 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m13, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m13, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m14, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m14, %m14 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m14, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m14, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m15, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m15, %m15 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m15, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m15, %ormt0_7 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_4, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_4, %mt0_4 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_4, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_4, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_5, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_5, %mt0_5 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_5, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_5, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_6, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_6, %mt0_6 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_6, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_6, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_7, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_7, %mt0_7 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_7, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_7, %ormt1_3 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_2, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_2, %mt1_2 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_2, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_2, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_3, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_3, %mt1_3 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_3, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_3, %ormt2_1 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_1, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_1, %mt2_1 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_1, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_1, %ormt3_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<2097152xf32>
          %dq0_0 = arith.subf %vq0_0, %mt3_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<2097152xf32>
          %dq0_1 = arith.subf %vq0_1, %mt3_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq1_0 = arith.addi %qstep_base, %col2 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<2097152xf32>
          %dq1_0 = arith.subf %vq1_0, %mt3_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col3 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<2097152xf32>
          %dq1_1 = arith.subf %vq1_1, %mt3_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq2_0 = arith.addi %qstep_base, %col4 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<2097152xf32>
          %dq2_0 = arith.subf %vq2_0, %mt3_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col5 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<2097152xf32>
          %dq2_1 = arith.subf %vq2_1, %mt3_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq3_0 = arith.addi %qstep_base, %col6 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<2097152xf32>
          %dq3_0 = arith.subf %vq3_0, %mt3_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col7 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<2097152xf32>
          %dq3_1 = arith.subf %vq3_1, %mt3_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq4_0 = arith.addi %qstep_base, %col8 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<2097152xf32>
          %dq4_0 = arith.subf %vq4_0, %mt3_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col9 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<2097152xf32>
          %dq4_1 = arith.subf %vq4_1, %mt3_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq5_0 = arith.addi %qstep_base, %col10 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<2097152xf32>
          %dq5_0 = arith.subf %vq5_0, %mt3_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col11 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<2097152xf32>
          %dq5_1 = arith.subf %vq5_1, %mt3_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq6_0 = arith.addi %qstep_base, %col12 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<2097152xf32>
          %dq6_0 = arith.subf %vq6_0, %mt3_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col13 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<2097152xf32>
          %dq6_1 = arith.subf %vq6_1, %mt3_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq7_0 = arith.addi %qstep_base, %col14 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<2097152xf32>
          %dq7_0 = arith.subf %vq7_0, %mt3_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col15 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<2097152xf32>
          %dq7_1 = arith.subf %vq7_1, %mt3_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq8_0 = arith.addi %qstep_base, %col16 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<2097152xf32>
          %dq8_0 = arith.subf %vq8_0, %mt3_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq8_1 = arith.addi %qstep_base, %col17 : index
          %vq8_1 = memref.load %x[%iq8_1] : memref<2097152xf32>
          %dq8_1 = arith.subf %vq8_1, %mt3_0 : f32
          %eq8_1 = math.exp %dq8_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_1 = arith.addf %nq8_0, %eq8_1 : f32
          %iq9_0 = arith.addi %qstep_base, %col18 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<2097152xf32>
          %dq9_0 = arith.subf %vq9_0, %mt3_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq9_1 = arith.addi %qstep_base, %col19 : index
          %vq9_1 = memref.load %x[%iq9_1] : memref<2097152xf32>
          %dq9_1 = arith.subf %vq9_1, %mt3_0 : f32
          %eq9_1 = math.exp %dq9_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_1 = arith.addf %nq9_0, %eq9_1 : f32
          %iq10_0 = arith.addi %qstep_base, %col20 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<2097152xf32>
          %dq10_0 = arith.subf %vq10_0, %mt3_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq10_1 = arith.addi %qstep_base, %col21 : index
          %vq10_1 = memref.load %x[%iq10_1] : memref<2097152xf32>
          %dq10_1 = arith.subf %vq10_1, %mt3_0 : f32
          %eq10_1 = math.exp %dq10_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_1 = arith.addf %nq10_0, %eq10_1 : f32
          %iq11_0 = arith.addi %qstep_base, %col22 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<2097152xf32>
          %dq11_0 = arith.subf %vq11_0, %mt3_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq11_1 = arith.addi %qstep_base, %col23 : index
          %vq11_1 = memref.load %x[%iq11_1] : memref<2097152xf32>
          %dq11_1 = arith.subf %vq11_1, %mt3_0 : f32
          %eq11_1 = math.exp %dq11_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_1 = arith.addf %nq11_0, %eq11_1 : f32
          %iq12_0 = arith.addi %qstep_base, %col24 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<2097152xf32>
          %dq12_0 = arith.subf %vq12_0, %mt3_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq12_1 = arith.addi %qstep_base, %col25 : index
          %vq12_1 = memref.load %x[%iq12_1] : memref<2097152xf32>
          %dq12_1 = arith.subf %vq12_1, %mt3_0 : f32
          %eq12_1 = math.exp %dq12_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_1 = arith.addf %nq12_0, %eq12_1 : f32
          %iq13_0 = arith.addi %qstep_base, %col26 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<2097152xf32>
          %dq13_0 = arith.subf %vq13_0, %mt3_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq13_1 = arith.addi %qstep_base, %col27 : index
          %vq13_1 = memref.load %x[%iq13_1] : memref<2097152xf32>
          %dq13_1 = arith.subf %vq13_1, %mt3_0 : f32
          %eq13_1 = math.exp %dq13_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_1 = arith.addf %nq13_0, %eq13_1 : f32
          %iq14_0 = arith.addi %qstep_base, %col28 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<2097152xf32>
          %dq14_0 = arith.subf %vq14_0, %mt3_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq14_1 = arith.addi %qstep_base, %col29 : index
          %vq14_1 = memref.load %x[%iq14_1] : memref<2097152xf32>
          %dq14_1 = arith.subf %vq14_1, %mt3_0 : f32
          %eq14_1 = math.exp %dq14_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_1 = arith.addf %nq14_0, %eq14_1 : f32
          %iq15_0 = arith.addi %qstep_base, %col30 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<2097152xf32>
          %dq15_0 = arith.subf %vq15_0, %mt3_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq15_1 = arith.addi %qstep_base, %col31 : index
          %vq15_1 = memref.load %x[%iq15_1] : memref<2097152xf32>
          %dq15_1 = arith.subf %vq15_1, %mt3_0 : f32
          %eq15_1 = math.exp %dq15_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_1 = arith.addf %nq15_0, %eq15_1 : f32
          scf.yield %nq0_1, %nq1_1, %nq2_1, %nq3_1, %nq4_1, %nq5_1, %nq6_1, %nq7_1, %nq8_1, %nq9_1, %nq10_1, %nq11_1, %nq12_1, %nq13_1, %nq14_1, %nq15_1 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s8 : f32
        %st0_1 = arith.addf %s1, %s9 : f32
        %st0_2 = arith.addf %s2, %s10 : f32
        %st0_3 = arith.addf %s3, %s11 : f32
        %st0_4 = arith.addf %s4, %s12 : f32
        %st0_5 = arith.addf %s5, %s13 : f32
        %st0_6 = arith.addf %s6, %s14 : f32
        %st0_7 = arith.addf %s7, %s15 : f32
        %st1_0 = arith.addf %st0_0, %st0_4 : f32
        %st1_1 = arith.addf %st0_1, %st0_5 : f32
        %st1_2 = arith.addf %st0_2, %st0_6 : f32
        %st1_3 = arith.addf %st0_3, %st0_7 : f32
        %st2_0 = arith.addf %st1_0, %st1_2 : f32
        %st2_1 = arith.addf %st1_1, %st1_3 : f32
        %st3_0 = arith.addf %st2_0, %st2_1 : f32
        %inverse = arith.divf %unit, %st3_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<2097152xf32>
        %difference = arith.subf %xv, %mt3_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<2097152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @to_nhwc_1(%input: memref<2097152xf32>, %nhwc: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 512 : index
    %bstride = arith.constant 262144 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 512 : index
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
          %x = memref.load %input[%addr] : memref<2097152xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_1(%x: memref<2097152xf32>, %col: memref<18874368xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c3 = arith.constant 3 : index
    %c64 = arith.constant 64 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c7 = arith.constant 7 : index
    %c65 = arith.constant 65 : index
    %c63 = arith.constant 63 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c128 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c64 : index
      %r3 = arith.divui %r2, %c64 : index
      %oy = arith.remui %r3, %c8 : index
      %nb_raw = arith.divui %r3, %c8 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c9 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c7 : index
      %iy = arith.remui %sy, %c8 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c65 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c63 : index
      %ix = arith.remui %sx, %c64 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c8 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c64 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c512 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<2097152xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<18874368xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_1(%w: memref<2359296xf32>, %out: memref<2359296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<2359296xf32>
      memref.store %wl, %out[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<18874368xf32>, %b: memref<2359296xf32>, %c: memref<6291456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4608 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 4608 : index
    %rb = arith.constant 4096 : index
    %sb = arith.constant 1536 : index
    %sa = arith.constant 1536 : index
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
          %av = memref.load %a[%a_index] : memref<18874368xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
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
        memref.store %dot, %c[%c_index] : memref<6291456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_6(%x: memref<2097152xf32>, %y: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %steps = arith.constant 4 : index
    %step_pitch = arith.constant 16 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<2097152xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<2097152xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<2097152xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<2097152xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<2097152xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<2097152xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<2097152xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<2097152xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip8_0 = arith.addi %pstep_base, %col8 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<2097152xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip9_0 = arith.addi %pstep_base, %col9 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<2097152xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip10_0 = arith.addi %pstep_base, %col10 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<2097152xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip11_0 = arith.addi %pstep_base, %col11 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<2097152xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip12_0 = arith.addi %pstep_base, %col12 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<2097152xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip13_0 = arith.addi %pstep_base, %col13 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<2097152xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip14_0 = arith.addi %pstep_base, %col14 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<2097152xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip15_0 = arith.addi %pstep_base, %col15 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<2097152xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0, %np8_0, %np9_0, %np10_0, %np11_0, %np12_0, %np13_0, %np14_0, %np15_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m8, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m8, %m8 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m8, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m8, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m9, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m9, %m9 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m9, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m9, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m10, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m10, %m10 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m10, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m10, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m11, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m11, %m11 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m11, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m11, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m12, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m12, %m12 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m12, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m12, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m13, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m13, %m13 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m13, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m13, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m14, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m14, %m14 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m14, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m14, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m15, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m15, %m15 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m15, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m15, %ormt0_7 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_4, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_4, %mt0_4 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_4, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_4, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_5, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_5, %mt0_5 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_5, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_5, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_6, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_6, %mt0_6 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_6, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_6, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_7, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_7, %mt0_7 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_7, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_7, %ormt1_3 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_2, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_2, %mt1_2 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_2, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_2, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_3, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_3, %mt1_3 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_3, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_3, %ormt2_1 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_1, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_1, %mt2_1 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_1, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_1, %ormt3_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<2097152xf32>
          %dq0_0 = arith.subf %vq0_0, %mt3_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<2097152xf32>
          %dq1_0 = arith.subf %vq1_0, %mt3_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<2097152xf32>
          %dq2_0 = arith.subf %vq2_0, %mt3_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<2097152xf32>
          %dq3_0 = arith.subf %vq3_0, %mt3_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<2097152xf32>
          %dq4_0 = arith.subf %vq4_0, %mt3_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<2097152xf32>
          %dq5_0 = arith.subf %vq5_0, %mt3_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<2097152xf32>
          %dq6_0 = arith.subf %vq6_0, %mt3_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<2097152xf32>
          %dq7_0 = arith.subf %vq7_0, %mt3_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq8_0 = arith.addi %qstep_base, %col8 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<2097152xf32>
          %dq8_0 = arith.subf %vq8_0, %mt3_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq9_0 = arith.addi %qstep_base, %col9 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<2097152xf32>
          %dq9_0 = arith.subf %vq9_0, %mt3_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq10_0 = arith.addi %qstep_base, %col10 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<2097152xf32>
          %dq10_0 = arith.subf %vq10_0, %mt3_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq11_0 = arith.addi %qstep_base, %col11 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<2097152xf32>
          %dq11_0 = arith.subf %vq11_0, %mt3_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq12_0 = arith.addi %qstep_base, %col12 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<2097152xf32>
          %dq12_0 = arith.subf %vq12_0, %mt3_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq13_0 = arith.addi %qstep_base, %col13 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<2097152xf32>
          %dq13_0 = arith.subf %vq13_0, %mt3_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq14_0 = arith.addi %qstep_base, %col14 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<2097152xf32>
          %dq14_0 = arith.subf %vq14_0, %mt3_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq15_0 = arith.addi %qstep_base, %col15 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<2097152xf32>
          %dq15_0 = arith.subf %vq15_0, %mt3_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0, %nq8_0, %nq9_0, %nq10_0, %nq11_0, %nq12_0, %nq13_0, %nq14_0, %nq15_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s8 : f32
        %st0_1 = arith.addf %s1, %s9 : f32
        %st0_2 = arith.addf %s2, %s10 : f32
        %st0_3 = arith.addf %s3, %s11 : f32
        %st0_4 = arith.addf %s4, %s12 : f32
        %st0_5 = arith.addf %s5, %s13 : f32
        %st0_6 = arith.addf %s6, %s14 : f32
        %st0_7 = arith.addf %s7, %s15 : f32
        %st1_0 = arith.addf %st0_0, %st0_4 : f32
        %st1_1 = arith.addf %st0_1, %st0_5 : f32
        %st1_2 = arith.addf %st0_2, %st0_6 : f32
        %st1_3 = arith.addf %st0_3, %st0_7 : f32
        %st2_0 = arith.addf %st1_0, %st1_2 : f32
        %st2_1 = arith.addf %st1_1, %st1_3 : f32
        %st3_0 = arith.addf %st2_0, %st2_1 : f32
        %inverse = arith.divf %unit, %st3_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<2097152xf32>
        %difference = arith.subf %xv, %mt3_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<2097152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @pool_2(%input: memref<2097152xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 8 : index
    %width = arith.constant 64 : index
    %plane = arith.constant 512 : index
    %outputs = arith.constant 128 : index
    %inner = arith.constant 128 : index
    %outer_pitch = arith.constant 512 : index
    %output_width = arith.constant 32 : index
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
          %loaded = memref.load %input[%address] : memref<2097152xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_2(%input: memref<524288xf32>, %nhwc: memref<524288xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 128 : index
    %bstride = arith.constant 65536 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 512 : index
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
          %x = memref.load %input[%addr] : memref<524288xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_2(%x: memref<524288xf32>, %col: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c5 = arith.constant 5 : index
    %c33 = arith.constant 33 : index
    %c31 = arith.constant 31 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c128 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c32 : index
      %r3 = arith.divui %r2, %c32 : index
      %oy = arith.remui %r3, %c4 : index
      %nb_raw = arith.divui %r3, %c4 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c5 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c3 : index
      %iy = arith.remui %sy, %c4 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c33 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c31 : index
      %ix = arith.remui %sx, %c32 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c4 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c32 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c512 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<524288xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_2(%w: memref<4718592xf32>, %out: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<4718592xf32>
      memref.store %wl, %out[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<4718592xf32>, %b: memref<4718592xf32>, %c: memref<6291456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4608 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 4608 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 768 : index
    %sa = arith.constant 768 : index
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
          %av = memref.load %a[%a_index] : memref<4718592xf32>
          %bv = memref.load %b[%b_index] : memref<4718592xf32>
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
        memref.store %dot, %c[%c_index] : memref<6291456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<6291456xf32>, %bias: memref<1024xf32>, %out: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c256 = arith.constant 256 : index
    %c1048576 = arith.constant 1048576 : index
    %c2097152 = arith.constant 2097152 : index
    %c3145728 = arith.constant 3145728 : index
    %c4194304 = arith.constant 4194304 : index
    %c5242880 = arith.constant 5242880 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c256 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %v0 = memref.load %w[%i] : memref<6291456xf32>
      %q1 = arith.addi %i, %c1048576 : index
      %v1 = memref.load %w[%q1] : memref<6291456xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c2097152 : index
      %v2 = memref.load %w[%q2] : memref<6291456xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c3145728 : index
      %v3 = memref.load %w[%q3] : memref<6291456xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c4194304 : index
      %v4 = memref.load %w[%q4] : memref<6291456xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c5242880 : index
      %v5 = memref.load %w[%q5] : memref<6291456xf32>
      %s5 = arith.addf %s4, %v5 : f32
      %bv = memref.load %bias[%c] : memref<1024xf32>
      %biased = arith.addf %s5, %bv : f32
      memref.store %biased, %out[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_1(%x: memref<1048576xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %variance: memref<1024xf32>, %running_mean: memref<1024xf32>, %running_var: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 128 : index
    %chw = arith.constant 131072 : index
    %channels = arith.constant 1024 : index
    %d = arith.constant 1024 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44800000 : f32
    %fdegrees = arith.constant 0x447FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<1048576xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<1048576xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<1024xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<1024xf32>
        memref.store %var, %variance[%slot_index] : memref<1024xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<1024xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<1024xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<1024xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<1024xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_4(%x: memref<1048576xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 128 : index
    %channels = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1048576xf32>
      %mean = memref.load %save_mean[%channel] : memref<1024xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1024xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1024xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1024xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw_1(%src: memref<1048576xf32>, %dst: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 128 : index
    %channels = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<1048576xf32>
      memref.store %v, %dst[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row_7(%x: memref<1048576xf32>, %y: memref<1048576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 32 : index
    %steps = arith.constant 4 : index
    %step_pitch = arith.constant 8 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<1048576xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<1048576xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<1048576xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<1048576xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<1048576xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<1048576xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<1048576xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<1048576xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0 : f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m4, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m4, %m4 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m4, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m4, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m5, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m5, %m5 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m5, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m5, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m6, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m6, %m6 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m6, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m6, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m7, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m7, %m7 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m7, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m7, %ormt0_3 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_2, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_2, %mt0_2 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_2, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_2, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_3, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_3, %mt0_3 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_3, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_3, %ormt1_1 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_1, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_1, %mt1_1 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_1, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_1, %ormt2_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<1048576xf32>
          %dq0_0 = arith.subf %vq0_0, %mt2_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<1048576xf32>
          %dq1_0 = arith.subf %vq1_0, %mt2_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<1048576xf32>
          %dq2_0 = arith.subf %vq2_0, %mt2_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<1048576xf32>
          %dq3_0 = arith.subf %vq3_0, %mt2_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<1048576xf32>
          %dq4_0 = arith.subf %vq4_0, %mt2_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<1048576xf32>
          %dq5_0 = arith.subf %vq5_0, %mt2_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<1048576xf32>
          %dq6_0 = arith.subf %vq6_0, %mt2_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<1048576xf32>
          %dq7_0 = arith.subf %vq7_0, %mt2_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0 : f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s4 : f32
        %st0_1 = arith.addf %s1, %s5 : f32
        %st0_2 = arith.addf %s2, %s6 : f32
        %st0_3 = arith.addf %s3, %s7 : f32
        %st1_0 = arith.addf %st0_0, %st0_2 : f32
        %st1_1 = arith.addf %st0_1, %st0_3 : f32
        %st2_0 = arith.addf %st1_0, %st1_1 : f32
        %inverse = arith.divf %unit, %st2_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<1048576xf32>
        %difference = arith.subf %xv, %mt2_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<1048576xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @to_nhwc_3(%input: memref<1048576xf32>, %nhwc: memref<1048576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 128 : index
    %bstride = arith.constant 131072 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 1024 : index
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
          %x = memref.load %input[%addr] : memref<1048576xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_3(%x: memref<1048576xf32>, %col: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c256 = arith.constant 256 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c5 = arith.constant 5 : index
    %c33 = arith.constant 33 : index
    %c31 = arith.constant 31 : index
    %c1024 = arith.constant 1024 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c256 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c256 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c32 : index
      %r3 = arith.divui %r2, %c32 : index
      %oy = arith.remui %r3, %c4 : index
      %nb_raw = arith.divui %r3, %c4 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c5 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c3 : index
      %iy = arith.remui %sy, %c4 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c33 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c31 : index
      %ix = arith.remui %sx, %c32 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c4 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c32 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c1024 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<1048576xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<9437184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_3(%w: memref<9437184xf32>, %out: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c256 = arith.constant 256 : index
    %c9 = arith.constant 9 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c256 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c256 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c1024 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<9437184xf32>
      memref.store %wl, %out[%i] : memref<9437184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<9437184xf32>, %b: memref<9437184xf32>, %c: memref<6291456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 9216 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 9216 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 1536 : index
    %sa = arith.constant 1536 : index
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
          %av = memref.load %a[%a_index] : memref<9437184xf32>
          %bv = memref.load %b[%b_index] : memref<9437184xf32>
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
        memref.store %dot, %c[%c_index] : memref<6291456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tconv_weight(%weight: memref<2097152xf32>, %output: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c1024 : index
      %r = arith.divui %i, %c1024 : index
      %im = arith.muli %ic, %c2048 : index
      %src = arith.addi %im, %r : index
      %v = memref.load %weight[%src] : memref<2097152xf32>
      memref.store %v, %output[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched(%a: memref<2097152xf32>, %b: memref<1048576xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 128 : index
    %rb = arith.constant 2048 : index
    %sb = arith.constant 131072 : index
    %sa = arith.constant 0 : index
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
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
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
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tconv_gather(%ws: memref<2097152xf32>, %bias: memref<512xf32>, %output: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c8 = arith.constant 8 : index
    %c512 = arith.constant 512 : index
    %c2 = arith.constant 2 : index
    %c2048 = arith.constant 2048 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %ox = arith.remui %i, %c64 : index
      %r0 = arith.divui %i, %c64 : index
      %oy = arith.remui %r0, %c8 : index
      %r1 = arith.divui %r0, %c8 : index
      %oc = arith.remui %r1, %c512 : index
      %n = arith.divui %r1, %c512 : index
      %y = arith.divui %oy, %c2 : index
      %a = arith.remui %oy, %c2 : index
      %x = arith.divui %ox, %c2 : index
      %b = arith.remui %ox, %c2 : index
      %t0 = arith.muli %oc, %c2 : index
      %t1 = arith.addi %t0, %a : index
      %t2 = arith.muli %t1, %c2 : index
      %t3 = arith.addi %t2, %b : index
      %nb = arith.muli %n, %c2048 : index
      %row = arith.addi %nb, %t3 : index
      %rp = arith.muli %row, %c128 : index
      %yw = arith.muli %y, %c32 : index
      %s0 = arith.addi %rp, %yw : index
      %src = arith.addi %s0, %x : index
      %v = memref.load %ws[%src] : memref<2097152xf32>
      %bv = memref.load %bias[%oc] : memref<512xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<2097152xf32>, %in_1: memref<2097152xf32>, %output: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c524288 = arith.constant 524288 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %c262144 = arith.constant 262144 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c524288 : index
      %cr = arith.divui %i, %c512 : index
      %c = arith.remui %cr, %c1024 : index
      %r = arith.remui %i, %c512 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c512 : index
      %cb0 = arith.muli %lc0, %c512 : index
      %qb0 = arith.muli %q, %c262144 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<2097152xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c512 : index
      %cb1 = arith.muli %lc1, %c512 : index
      %qb1 = arith.muli %q, %c262144 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<2097152xf32>
      %lt0 = arith.cmpi ult, %c, %c512 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc_4(%input: memref<4194304xf32>, %nhwc: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 512 : index
    %bstride = arith.constant 524288 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 1024 : index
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
          %x = memref.load %input[%addr] : memref<4194304xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_4(%x: memref<4194304xf32>, %col: memref<37748736xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c256 = arith.constant 256 : index
    %c3 = arith.constant 3 : index
    %c64 = arith.constant 64 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c7 = arith.constant 7 : index
    %c65 = arith.constant 65 : index
    %c63 = arith.constant 63 : index
    %c1024 = arith.constant 1024 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c256 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c256 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c64 : index
      %r3 = arith.divui %r2, %c64 : index
      %oy = arith.remui %r3, %c8 : index
      %nb_raw = arith.divui %r3, %c8 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c9 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c7 : index
      %iy = arith.remui %sy, %c8 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c65 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c63 : index
      %ix = arith.remui %sx, %c64 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c8 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c64 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c1024 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<4194304xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<37748736xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_4(%w: memref<4718592xf32>, %out: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c256 = arith.constant 256 : index
    %c9 = arith.constant 9 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c256 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c256 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c1024 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<4718592xf32>
      memref.store %wl, %out[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<37748736xf32>, %b: memref<4718592xf32>, %c: memref<6291456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 9216 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 9216 : index
    %rb = arith.constant 4096 : index
    %sb = arith.constant 3072 : index
    %sa = arith.constant 3072 : index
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
          %av = memref.load %a[%a_index] : memref<37748736xf32>
          %bv = memref.load %b[%b_index] : memref<4718592xf32>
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
        memref.store %dot, %c[%c_index] : memref<6291456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_8(%x: memref<2097152xf32>, %y: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %steps = arith.constant 1 : index
    %step_pitch = arith.constant 64 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %col32 = arith.constant 32 : index
    %col33 = arith.constant 33 : index
    %col34 = arith.constant 34 : index
    %col35 = arith.constant 35 : index
    %col36 = arith.constant 36 : index
    %col37 = arith.constant 37 : index
    %col38 = arith.constant 38 : index
    %col39 = arith.constant 39 : index
    %col40 = arith.constant 40 : index
    %col41 = arith.constant 41 : index
    %col42 = arith.constant 42 : index
    %col43 = arith.constant 43 : index
    %col44 = arith.constant 44 : index
    %col45 = arith.constant 45 : index
    %col46 = arith.constant 46 : index
    %col47 = arith.constant 47 : index
    %col48 = arith.constant 48 : index
    %col49 = arith.constant 49 : index
    %col50 = arith.constant 50 : index
    %col51 = arith.constant 51 : index
    %col52 = arith.constant 52 : index
    %col53 = arith.constant 53 : index
    %col54 = arith.constant 54 : index
    %col55 = arith.constant 55 : index
    %col56 = arith.constant 56 : index
    %col57 = arith.constant 57 : index
    %col58 = arith.constant 58 : index
    %col59 = arith.constant 59 : index
    %col60 = arith.constant 60 : index
    %col61 = arith.constant 61 : index
    %col62 = arith.constant 62 : index
    %col63 = arith.constant 63 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<2097152xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<2097152xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip0_2 = arith.addi %pstep_base, %col2 : index
          %vp0_2 = memref.load %x[%ip0_2] : memref<2097152xf32>
          %gtp0_2 = arith.cmpf ogt, %vp0_2, %np0_1 : f32
          %unp0_2 = arith.cmpf uno, %vp0_2, %vp0_2 : f32
          %orp0_2 = arith.select %gtp0_2, %vp0_2, %np0_1 : f32
          %np0_2 = arith.select %unp0_2, %vp0_2, %orp0_2 : f32
          %ip0_3 = arith.addi %pstep_base, %col3 : index
          %vp0_3 = memref.load %x[%ip0_3] : memref<2097152xf32>
          %gtp0_3 = arith.cmpf ogt, %vp0_3, %np0_2 : f32
          %unp0_3 = arith.cmpf uno, %vp0_3, %vp0_3 : f32
          %orp0_3 = arith.select %gtp0_3, %vp0_3, %np0_2 : f32
          %np0_3 = arith.select %unp0_3, %vp0_3, %orp0_3 : f32
          %ip1_0 = arith.addi %pstep_base, %col4 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<2097152xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col5 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<2097152xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip1_2 = arith.addi %pstep_base, %col6 : index
          %vp1_2 = memref.load %x[%ip1_2] : memref<2097152xf32>
          %gtp1_2 = arith.cmpf ogt, %vp1_2, %np1_1 : f32
          %unp1_2 = arith.cmpf uno, %vp1_2, %vp1_2 : f32
          %orp1_2 = arith.select %gtp1_2, %vp1_2, %np1_1 : f32
          %np1_2 = arith.select %unp1_2, %vp1_2, %orp1_2 : f32
          %ip1_3 = arith.addi %pstep_base, %col7 : index
          %vp1_3 = memref.load %x[%ip1_3] : memref<2097152xf32>
          %gtp1_3 = arith.cmpf ogt, %vp1_3, %np1_2 : f32
          %unp1_3 = arith.cmpf uno, %vp1_3, %vp1_3 : f32
          %orp1_3 = arith.select %gtp1_3, %vp1_3, %np1_2 : f32
          %np1_3 = arith.select %unp1_3, %vp1_3, %orp1_3 : f32
          %ip2_0 = arith.addi %pstep_base, %col8 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<2097152xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col9 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<2097152xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip2_2 = arith.addi %pstep_base, %col10 : index
          %vp2_2 = memref.load %x[%ip2_2] : memref<2097152xf32>
          %gtp2_2 = arith.cmpf ogt, %vp2_2, %np2_1 : f32
          %unp2_2 = arith.cmpf uno, %vp2_2, %vp2_2 : f32
          %orp2_2 = arith.select %gtp2_2, %vp2_2, %np2_1 : f32
          %np2_2 = arith.select %unp2_2, %vp2_2, %orp2_2 : f32
          %ip2_3 = arith.addi %pstep_base, %col11 : index
          %vp2_3 = memref.load %x[%ip2_3] : memref<2097152xf32>
          %gtp2_3 = arith.cmpf ogt, %vp2_3, %np2_2 : f32
          %unp2_3 = arith.cmpf uno, %vp2_3, %vp2_3 : f32
          %orp2_3 = arith.select %gtp2_3, %vp2_3, %np2_2 : f32
          %np2_3 = arith.select %unp2_3, %vp2_3, %orp2_3 : f32
          %ip3_0 = arith.addi %pstep_base, %col12 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<2097152xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col13 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<2097152xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip3_2 = arith.addi %pstep_base, %col14 : index
          %vp3_2 = memref.load %x[%ip3_2] : memref<2097152xf32>
          %gtp3_2 = arith.cmpf ogt, %vp3_2, %np3_1 : f32
          %unp3_2 = arith.cmpf uno, %vp3_2, %vp3_2 : f32
          %orp3_2 = arith.select %gtp3_2, %vp3_2, %np3_1 : f32
          %np3_2 = arith.select %unp3_2, %vp3_2, %orp3_2 : f32
          %ip3_3 = arith.addi %pstep_base, %col15 : index
          %vp3_3 = memref.load %x[%ip3_3] : memref<2097152xf32>
          %gtp3_3 = arith.cmpf ogt, %vp3_3, %np3_2 : f32
          %unp3_3 = arith.cmpf uno, %vp3_3, %vp3_3 : f32
          %orp3_3 = arith.select %gtp3_3, %vp3_3, %np3_2 : f32
          %np3_3 = arith.select %unp3_3, %vp3_3, %orp3_3 : f32
          %ip4_0 = arith.addi %pstep_base, %col16 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<2097152xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col17 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<2097152xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip4_2 = arith.addi %pstep_base, %col18 : index
          %vp4_2 = memref.load %x[%ip4_2] : memref<2097152xf32>
          %gtp4_2 = arith.cmpf ogt, %vp4_2, %np4_1 : f32
          %unp4_2 = arith.cmpf uno, %vp4_2, %vp4_2 : f32
          %orp4_2 = arith.select %gtp4_2, %vp4_2, %np4_1 : f32
          %np4_2 = arith.select %unp4_2, %vp4_2, %orp4_2 : f32
          %ip4_3 = arith.addi %pstep_base, %col19 : index
          %vp4_3 = memref.load %x[%ip4_3] : memref<2097152xf32>
          %gtp4_3 = arith.cmpf ogt, %vp4_3, %np4_2 : f32
          %unp4_3 = arith.cmpf uno, %vp4_3, %vp4_3 : f32
          %orp4_3 = arith.select %gtp4_3, %vp4_3, %np4_2 : f32
          %np4_3 = arith.select %unp4_3, %vp4_3, %orp4_3 : f32
          %ip5_0 = arith.addi %pstep_base, %col20 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<2097152xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col21 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<2097152xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip5_2 = arith.addi %pstep_base, %col22 : index
          %vp5_2 = memref.load %x[%ip5_2] : memref<2097152xf32>
          %gtp5_2 = arith.cmpf ogt, %vp5_2, %np5_1 : f32
          %unp5_2 = arith.cmpf uno, %vp5_2, %vp5_2 : f32
          %orp5_2 = arith.select %gtp5_2, %vp5_2, %np5_1 : f32
          %np5_2 = arith.select %unp5_2, %vp5_2, %orp5_2 : f32
          %ip5_3 = arith.addi %pstep_base, %col23 : index
          %vp5_3 = memref.load %x[%ip5_3] : memref<2097152xf32>
          %gtp5_3 = arith.cmpf ogt, %vp5_3, %np5_2 : f32
          %unp5_3 = arith.cmpf uno, %vp5_3, %vp5_3 : f32
          %orp5_3 = arith.select %gtp5_3, %vp5_3, %np5_2 : f32
          %np5_3 = arith.select %unp5_3, %vp5_3, %orp5_3 : f32
          %ip6_0 = arith.addi %pstep_base, %col24 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<2097152xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col25 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<2097152xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip6_2 = arith.addi %pstep_base, %col26 : index
          %vp6_2 = memref.load %x[%ip6_2] : memref<2097152xf32>
          %gtp6_2 = arith.cmpf ogt, %vp6_2, %np6_1 : f32
          %unp6_2 = arith.cmpf uno, %vp6_2, %vp6_2 : f32
          %orp6_2 = arith.select %gtp6_2, %vp6_2, %np6_1 : f32
          %np6_2 = arith.select %unp6_2, %vp6_2, %orp6_2 : f32
          %ip6_3 = arith.addi %pstep_base, %col27 : index
          %vp6_3 = memref.load %x[%ip6_3] : memref<2097152xf32>
          %gtp6_3 = arith.cmpf ogt, %vp6_3, %np6_2 : f32
          %unp6_3 = arith.cmpf uno, %vp6_3, %vp6_3 : f32
          %orp6_3 = arith.select %gtp6_3, %vp6_3, %np6_2 : f32
          %np6_3 = arith.select %unp6_3, %vp6_3, %orp6_3 : f32
          %ip7_0 = arith.addi %pstep_base, %col28 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<2097152xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col29 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<2097152xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip7_2 = arith.addi %pstep_base, %col30 : index
          %vp7_2 = memref.load %x[%ip7_2] : memref<2097152xf32>
          %gtp7_2 = arith.cmpf ogt, %vp7_2, %np7_1 : f32
          %unp7_2 = arith.cmpf uno, %vp7_2, %vp7_2 : f32
          %orp7_2 = arith.select %gtp7_2, %vp7_2, %np7_1 : f32
          %np7_2 = arith.select %unp7_2, %vp7_2, %orp7_2 : f32
          %ip7_3 = arith.addi %pstep_base, %col31 : index
          %vp7_3 = memref.load %x[%ip7_3] : memref<2097152xf32>
          %gtp7_3 = arith.cmpf ogt, %vp7_3, %np7_2 : f32
          %unp7_3 = arith.cmpf uno, %vp7_3, %vp7_3 : f32
          %orp7_3 = arith.select %gtp7_3, %vp7_3, %np7_2 : f32
          %np7_3 = arith.select %unp7_3, %vp7_3, %orp7_3 : f32
          %ip8_0 = arith.addi %pstep_base, %col32 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<2097152xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip8_1 = arith.addi %pstep_base, %col33 : index
          %vp8_1 = memref.load %x[%ip8_1] : memref<2097152xf32>
          %gtp8_1 = arith.cmpf ogt, %vp8_1, %np8_0 : f32
          %unp8_1 = arith.cmpf uno, %vp8_1, %vp8_1 : f32
          %orp8_1 = arith.select %gtp8_1, %vp8_1, %np8_0 : f32
          %np8_1 = arith.select %unp8_1, %vp8_1, %orp8_1 : f32
          %ip8_2 = arith.addi %pstep_base, %col34 : index
          %vp8_2 = memref.load %x[%ip8_2] : memref<2097152xf32>
          %gtp8_2 = arith.cmpf ogt, %vp8_2, %np8_1 : f32
          %unp8_2 = arith.cmpf uno, %vp8_2, %vp8_2 : f32
          %orp8_2 = arith.select %gtp8_2, %vp8_2, %np8_1 : f32
          %np8_2 = arith.select %unp8_2, %vp8_2, %orp8_2 : f32
          %ip8_3 = arith.addi %pstep_base, %col35 : index
          %vp8_3 = memref.load %x[%ip8_3] : memref<2097152xf32>
          %gtp8_3 = arith.cmpf ogt, %vp8_3, %np8_2 : f32
          %unp8_3 = arith.cmpf uno, %vp8_3, %vp8_3 : f32
          %orp8_3 = arith.select %gtp8_3, %vp8_3, %np8_2 : f32
          %np8_3 = arith.select %unp8_3, %vp8_3, %orp8_3 : f32
          %ip9_0 = arith.addi %pstep_base, %col36 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<2097152xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip9_1 = arith.addi %pstep_base, %col37 : index
          %vp9_1 = memref.load %x[%ip9_1] : memref<2097152xf32>
          %gtp9_1 = arith.cmpf ogt, %vp9_1, %np9_0 : f32
          %unp9_1 = arith.cmpf uno, %vp9_1, %vp9_1 : f32
          %orp9_1 = arith.select %gtp9_1, %vp9_1, %np9_0 : f32
          %np9_1 = arith.select %unp9_1, %vp9_1, %orp9_1 : f32
          %ip9_2 = arith.addi %pstep_base, %col38 : index
          %vp9_2 = memref.load %x[%ip9_2] : memref<2097152xf32>
          %gtp9_2 = arith.cmpf ogt, %vp9_2, %np9_1 : f32
          %unp9_2 = arith.cmpf uno, %vp9_2, %vp9_2 : f32
          %orp9_2 = arith.select %gtp9_2, %vp9_2, %np9_1 : f32
          %np9_2 = arith.select %unp9_2, %vp9_2, %orp9_2 : f32
          %ip9_3 = arith.addi %pstep_base, %col39 : index
          %vp9_3 = memref.load %x[%ip9_3] : memref<2097152xf32>
          %gtp9_3 = arith.cmpf ogt, %vp9_3, %np9_2 : f32
          %unp9_3 = arith.cmpf uno, %vp9_3, %vp9_3 : f32
          %orp9_3 = arith.select %gtp9_3, %vp9_3, %np9_2 : f32
          %np9_3 = arith.select %unp9_3, %vp9_3, %orp9_3 : f32
          %ip10_0 = arith.addi %pstep_base, %col40 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<2097152xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip10_1 = arith.addi %pstep_base, %col41 : index
          %vp10_1 = memref.load %x[%ip10_1] : memref<2097152xf32>
          %gtp10_1 = arith.cmpf ogt, %vp10_1, %np10_0 : f32
          %unp10_1 = arith.cmpf uno, %vp10_1, %vp10_1 : f32
          %orp10_1 = arith.select %gtp10_1, %vp10_1, %np10_0 : f32
          %np10_1 = arith.select %unp10_1, %vp10_1, %orp10_1 : f32
          %ip10_2 = arith.addi %pstep_base, %col42 : index
          %vp10_2 = memref.load %x[%ip10_2] : memref<2097152xf32>
          %gtp10_2 = arith.cmpf ogt, %vp10_2, %np10_1 : f32
          %unp10_2 = arith.cmpf uno, %vp10_2, %vp10_2 : f32
          %orp10_2 = arith.select %gtp10_2, %vp10_2, %np10_1 : f32
          %np10_2 = arith.select %unp10_2, %vp10_2, %orp10_2 : f32
          %ip10_3 = arith.addi %pstep_base, %col43 : index
          %vp10_3 = memref.load %x[%ip10_3] : memref<2097152xf32>
          %gtp10_3 = arith.cmpf ogt, %vp10_3, %np10_2 : f32
          %unp10_3 = arith.cmpf uno, %vp10_3, %vp10_3 : f32
          %orp10_3 = arith.select %gtp10_3, %vp10_3, %np10_2 : f32
          %np10_3 = arith.select %unp10_3, %vp10_3, %orp10_3 : f32
          %ip11_0 = arith.addi %pstep_base, %col44 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<2097152xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip11_1 = arith.addi %pstep_base, %col45 : index
          %vp11_1 = memref.load %x[%ip11_1] : memref<2097152xf32>
          %gtp11_1 = arith.cmpf ogt, %vp11_1, %np11_0 : f32
          %unp11_1 = arith.cmpf uno, %vp11_1, %vp11_1 : f32
          %orp11_1 = arith.select %gtp11_1, %vp11_1, %np11_0 : f32
          %np11_1 = arith.select %unp11_1, %vp11_1, %orp11_1 : f32
          %ip11_2 = arith.addi %pstep_base, %col46 : index
          %vp11_2 = memref.load %x[%ip11_2] : memref<2097152xf32>
          %gtp11_2 = arith.cmpf ogt, %vp11_2, %np11_1 : f32
          %unp11_2 = arith.cmpf uno, %vp11_2, %vp11_2 : f32
          %orp11_2 = arith.select %gtp11_2, %vp11_2, %np11_1 : f32
          %np11_2 = arith.select %unp11_2, %vp11_2, %orp11_2 : f32
          %ip11_3 = arith.addi %pstep_base, %col47 : index
          %vp11_3 = memref.load %x[%ip11_3] : memref<2097152xf32>
          %gtp11_3 = arith.cmpf ogt, %vp11_3, %np11_2 : f32
          %unp11_3 = arith.cmpf uno, %vp11_3, %vp11_3 : f32
          %orp11_3 = arith.select %gtp11_3, %vp11_3, %np11_2 : f32
          %np11_3 = arith.select %unp11_3, %vp11_3, %orp11_3 : f32
          %ip12_0 = arith.addi %pstep_base, %col48 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<2097152xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip12_1 = arith.addi %pstep_base, %col49 : index
          %vp12_1 = memref.load %x[%ip12_1] : memref<2097152xf32>
          %gtp12_1 = arith.cmpf ogt, %vp12_1, %np12_0 : f32
          %unp12_1 = arith.cmpf uno, %vp12_1, %vp12_1 : f32
          %orp12_1 = arith.select %gtp12_1, %vp12_1, %np12_0 : f32
          %np12_1 = arith.select %unp12_1, %vp12_1, %orp12_1 : f32
          %ip12_2 = arith.addi %pstep_base, %col50 : index
          %vp12_2 = memref.load %x[%ip12_2] : memref<2097152xf32>
          %gtp12_2 = arith.cmpf ogt, %vp12_2, %np12_1 : f32
          %unp12_2 = arith.cmpf uno, %vp12_2, %vp12_2 : f32
          %orp12_2 = arith.select %gtp12_2, %vp12_2, %np12_1 : f32
          %np12_2 = arith.select %unp12_2, %vp12_2, %orp12_2 : f32
          %ip12_3 = arith.addi %pstep_base, %col51 : index
          %vp12_3 = memref.load %x[%ip12_3] : memref<2097152xf32>
          %gtp12_3 = arith.cmpf ogt, %vp12_3, %np12_2 : f32
          %unp12_3 = arith.cmpf uno, %vp12_3, %vp12_3 : f32
          %orp12_3 = arith.select %gtp12_3, %vp12_3, %np12_2 : f32
          %np12_3 = arith.select %unp12_3, %vp12_3, %orp12_3 : f32
          %ip13_0 = arith.addi %pstep_base, %col52 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<2097152xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip13_1 = arith.addi %pstep_base, %col53 : index
          %vp13_1 = memref.load %x[%ip13_1] : memref<2097152xf32>
          %gtp13_1 = arith.cmpf ogt, %vp13_1, %np13_0 : f32
          %unp13_1 = arith.cmpf uno, %vp13_1, %vp13_1 : f32
          %orp13_1 = arith.select %gtp13_1, %vp13_1, %np13_0 : f32
          %np13_1 = arith.select %unp13_1, %vp13_1, %orp13_1 : f32
          %ip13_2 = arith.addi %pstep_base, %col54 : index
          %vp13_2 = memref.load %x[%ip13_2] : memref<2097152xf32>
          %gtp13_2 = arith.cmpf ogt, %vp13_2, %np13_1 : f32
          %unp13_2 = arith.cmpf uno, %vp13_2, %vp13_2 : f32
          %orp13_2 = arith.select %gtp13_2, %vp13_2, %np13_1 : f32
          %np13_2 = arith.select %unp13_2, %vp13_2, %orp13_2 : f32
          %ip13_3 = arith.addi %pstep_base, %col55 : index
          %vp13_3 = memref.load %x[%ip13_3] : memref<2097152xf32>
          %gtp13_3 = arith.cmpf ogt, %vp13_3, %np13_2 : f32
          %unp13_3 = arith.cmpf uno, %vp13_3, %vp13_3 : f32
          %orp13_3 = arith.select %gtp13_3, %vp13_3, %np13_2 : f32
          %np13_3 = arith.select %unp13_3, %vp13_3, %orp13_3 : f32
          %ip14_0 = arith.addi %pstep_base, %col56 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<2097152xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip14_1 = arith.addi %pstep_base, %col57 : index
          %vp14_1 = memref.load %x[%ip14_1] : memref<2097152xf32>
          %gtp14_1 = arith.cmpf ogt, %vp14_1, %np14_0 : f32
          %unp14_1 = arith.cmpf uno, %vp14_1, %vp14_1 : f32
          %orp14_1 = arith.select %gtp14_1, %vp14_1, %np14_0 : f32
          %np14_1 = arith.select %unp14_1, %vp14_1, %orp14_1 : f32
          %ip14_2 = arith.addi %pstep_base, %col58 : index
          %vp14_2 = memref.load %x[%ip14_2] : memref<2097152xf32>
          %gtp14_2 = arith.cmpf ogt, %vp14_2, %np14_1 : f32
          %unp14_2 = arith.cmpf uno, %vp14_2, %vp14_2 : f32
          %orp14_2 = arith.select %gtp14_2, %vp14_2, %np14_1 : f32
          %np14_2 = arith.select %unp14_2, %vp14_2, %orp14_2 : f32
          %ip14_3 = arith.addi %pstep_base, %col59 : index
          %vp14_3 = memref.load %x[%ip14_3] : memref<2097152xf32>
          %gtp14_3 = arith.cmpf ogt, %vp14_3, %np14_2 : f32
          %unp14_3 = arith.cmpf uno, %vp14_3, %vp14_3 : f32
          %orp14_3 = arith.select %gtp14_3, %vp14_3, %np14_2 : f32
          %np14_3 = arith.select %unp14_3, %vp14_3, %orp14_3 : f32
          %ip15_0 = arith.addi %pstep_base, %col60 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<2097152xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip15_1 = arith.addi %pstep_base, %col61 : index
          %vp15_1 = memref.load %x[%ip15_1] : memref<2097152xf32>
          %gtp15_1 = arith.cmpf ogt, %vp15_1, %np15_0 : f32
          %unp15_1 = arith.cmpf uno, %vp15_1, %vp15_1 : f32
          %orp15_1 = arith.select %gtp15_1, %vp15_1, %np15_0 : f32
          %np15_1 = arith.select %unp15_1, %vp15_1, %orp15_1 : f32
          %ip15_2 = arith.addi %pstep_base, %col62 : index
          %vp15_2 = memref.load %x[%ip15_2] : memref<2097152xf32>
          %gtp15_2 = arith.cmpf ogt, %vp15_2, %np15_1 : f32
          %unp15_2 = arith.cmpf uno, %vp15_2, %vp15_2 : f32
          %orp15_2 = arith.select %gtp15_2, %vp15_2, %np15_1 : f32
          %np15_2 = arith.select %unp15_2, %vp15_2, %orp15_2 : f32
          %ip15_3 = arith.addi %pstep_base, %col63 : index
          %vp15_3 = memref.load %x[%ip15_3] : memref<2097152xf32>
          %gtp15_3 = arith.cmpf ogt, %vp15_3, %np15_2 : f32
          %unp15_3 = arith.cmpf uno, %vp15_3, %vp15_3 : f32
          %orp15_3 = arith.select %gtp15_3, %vp15_3, %np15_2 : f32
          %np15_3 = arith.select %unp15_3, %vp15_3, %orp15_3 : f32
          scf.yield %np0_3, %np1_3, %np2_3, %np3_3, %np4_3, %np5_3, %np6_3, %np7_3, %np8_3, %np9_3, %np10_3, %np11_3, %np12_3, %np13_3, %np14_3, %np15_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m8, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m8, %m8 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m8, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m8, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m9, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m9, %m9 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m9, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m9, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m10, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m10, %m10 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m10, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m10, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m11, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m11, %m11 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m11, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m11, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m12, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m12, %m12 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m12, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m12, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m13, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m13, %m13 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m13, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m13, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m14, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m14, %m14 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m14, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m14, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m15, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m15, %m15 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m15, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m15, %ormt0_7 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_4, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_4, %mt0_4 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_4, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_4, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_5, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_5, %mt0_5 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_5, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_5, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_6, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_6, %mt0_6 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_6, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_6, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_7, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_7, %mt0_7 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_7, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_7, %ormt1_3 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_2, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_2, %mt1_2 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_2, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_2, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_3, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_3, %mt1_3 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_3, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_3, %ormt2_1 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_1, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_1, %mt2_1 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_1, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_1, %ormt3_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<2097152xf32>
          %dq0_0 = arith.subf %vq0_0, %mt3_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<2097152xf32>
          %dq0_1 = arith.subf %vq0_1, %mt3_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq0_2 = arith.addi %qstep_base, %col2 : index
          %vq0_2 = memref.load %x[%iq0_2] : memref<2097152xf32>
          %dq0_2 = arith.subf %vq0_2, %mt3_0 : f32
          %eq0_2 = math.exp %dq0_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_2 = arith.addf %nq0_1, %eq0_2 : f32
          %iq0_3 = arith.addi %qstep_base, %col3 : index
          %vq0_3 = memref.load %x[%iq0_3] : memref<2097152xf32>
          %dq0_3 = arith.subf %vq0_3, %mt3_0 : f32
          %eq0_3 = math.exp %dq0_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_3 = arith.addf %nq0_2, %eq0_3 : f32
          %iq1_0 = arith.addi %qstep_base, %col4 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<2097152xf32>
          %dq1_0 = arith.subf %vq1_0, %mt3_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col5 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<2097152xf32>
          %dq1_1 = arith.subf %vq1_1, %mt3_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq1_2 = arith.addi %qstep_base, %col6 : index
          %vq1_2 = memref.load %x[%iq1_2] : memref<2097152xf32>
          %dq1_2 = arith.subf %vq1_2, %mt3_0 : f32
          %eq1_2 = math.exp %dq1_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_2 = arith.addf %nq1_1, %eq1_2 : f32
          %iq1_3 = arith.addi %qstep_base, %col7 : index
          %vq1_3 = memref.load %x[%iq1_3] : memref<2097152xf32>
          %dq1_3 = arith.subf %vq1_3, %mt3_0 : f32
          %eq1_3 = math.exp %dq1_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_3 = arith.addf %nq1_2, %eq1_3 : f32
          %iq2_0 = arith.addi %qstep_base, %col8 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<2097152xf32>
          %dq2_0 = arith.subf %vq2_0, %mt3_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col9 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<2097152xf32>
          %dq2_1 = arith.subf %vq2_1, %mt3_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq2_2 = arith.addi %qstep_base, %col10 : index
          %vq2_2 = memref.load %x[%iq2_2] : memref<2097152xf32>
          %dq2_2 = arith.subf %vq2_2, %mt3_0 : f32
          %eq2_2 = math.exp %dq2_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_2 = arith.addf %nq2_1, %eq2_2 : f32
          %iq2_3 = arith.addi %qstep_base, %col11 : index
          %vq2_3 = memref.load %x[%iq2_3] : memref<2097152xf32>
          %dq2_3 = arith.subf %vq2_3, %mt3_0 : f32
          %eq2_3 = math.exp %dq2_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_3 = arith.addf %nq2_2, %eq2_3 : f32
          %iq3_0 = arith.addi %qstep_base, %col12 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<2097152xf32>
          %dq3_0 = arith.subf %vq3_0, %mt3_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col13 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<2097152xf32>
          %dq3_1 = arith.subf %vq3_1, %mt3_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq3_2 = arith.addi %qstep_base, %col14 : index
          %vq3_2 = memref.load %x[%iq3_2] : memref<2097152xf32>
          %dq3_2 = arith.subf %vq3_2, %mt3_0 : f32
          %eq3_2 = math.exp %dq3_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_2 = arith.addf %nq3_1, %eq3_2 : f32
          %iq3_3 = arith.addi %qstep_base, %col15 : index
          %vq3_3 = memref.load %x[%iq3_3] : memref<2097152xf32>
          %dq3_3 = arith.subf %vq3_3, %mt3_0 : f32
          %eq3_3 = math.exp %dq3_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_3 = arith.addf %nq3_2, %eq3_3 : f32
          %iq4_0 = arith.addi %qstep_base, %col16 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<2097152xf32>
          %dq4_0 = arith.subf %vq4_0, %mt3_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col17 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<2097152xf32>
          %dq4_1 = arith.subf %vq4_1, %mt3_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq4_2 = arith.addi %qstep_base, %col18 : index
          %vq4_2 = memref.load %x[%iq4_2] : memref<2097152xf32>
          %dq4_2 = arith.subf %vq4_2, %mt3_0 : f32
          %eq4_2 = math.exp %dq4_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_2 = arith.addf %nq4_1, %eq4_2 : f32
          %iq4_3 = arith.addi %qstep_base, %col19 : index
          %vq4_3 = memref.load %x[%iq4_3] : memref<2097152xf32>
          %dq4_3 = arith.subf %vq4_3, %mt3_0 : f32
          %eq4_3 = math.exp %dq4_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_3 = arith.addf %nq4_2, %eq4_3 : f32
          %iq5_0 = arith.addi %qstep_base, %col20 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<2097152xf32>
          %dq5_0 = arith.subf %vq5_0, %mt3_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col21 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<2097152xf32>
          %dq5_1 = arith.subf %vq5_1, %mt3_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq5_2 = arith.addi %qstep_base, %col22 : index
          %vq5_2 = memref.load %x[%iq5_2] : memref<2097152xf32>
          %dq5_2 = arith.subf %vq5_2, %mt3_0 : f32
          %eq5_2 = math.exp %dq5_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_2 = arith.addf %nq5_1, %eq5_2 : f32
          %iq5_3 = arith.addi %qstep_base, %col23 : index
          %vq5_3 = memref.load %x[%iq5_3] : memref<2097152xf32>
          %dq5_3 = arith.subf %vq5_3, %mt3_0 : f32
          %eq5_3 = math.exp %dq5_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_3 = arith.addf %nq5_2, %eq5_3 : f32
          %iq6_0 = arith.addi %qstep_base, %col24 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<2097152xf32>
          %dq6_0 = arith.subf %vq6_0, %mt3_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col25 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<2097152xf32>
          %dq6_1 = arith.subf %vq6_1, %mt3_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq6_2 = arith.addi %qstep_base, %col26 : index
          %vq6_2 = memref.load %x[%iq6_2] : memref<2097152xf32>
          %dq6_2 = arith.subf %vq6_2, %mt3_0 : f32
          %eq6_2 = math.exp %dq6_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_2 = arith.addf %nq6_1, %eq6_2 : f32
          %iq6_3 = arith.addi %qstep_base, %col27 : index
          %vq6_3 = memref.load %x[%iq6_3] : memref<2097152xf32>
          %dq6_3 = arith.subf %vq6_3, %mt3_0 : f32
          %eq6_3 = math.exp %dq6_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_3 = arith.addf %nq6_2, %eq6_3 : f32
          %iq7_0 = arith.addi %qstep_base, %col28 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<2097152xf32>
          %dq7_0 = arith.subf %vq7_0, %mt3_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col29 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<2097152xf32>
          %dq7_1 = arith.subf %vq7_1, %mt3_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq7_2 = arith.addi %qstep_base, %col30 : index
          %vq7_2 = memref.load %x[%iq7_2] : memref<2097152xf32>
          %dq7_2 = arith.subf %vq7_2, %mt3_0 : f32
          %eq7_2 = math.exp %dq7_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_2 = arith.addf %nq7_1, %eq7_2 : f32
          %iq7_3 = arith.addi %qstep_base, %col31 : index
          %vq7_3 = memref.load %x[%iq7_3] : memref<2097152xf32>
          %dq7_3 = arith.subf %vq7_3, %mt3_0 : f32
          %eq7_3 = math.exp %dq7_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_3 = arith.addf %nq7_2, %eq7_3 : f32
          %iq8_0 = arith.addi %qstep_base, %col32 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<2097152xf32>
          %dq8_0 = arith.subf %vq8_0, %mt3_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq8_1 = arith.addi %qstep_base, %col33 : index
          %vq8_1 = memref.load %x[%iq8_1] : memref<2097152xf32>
          %dq8_1 = arith.subf %vq8_1, %mt3_0 : f32
          %eq8_1 = math.exp %dq8_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_1 = arith.addf %nq8_0, %eq8_1 : f32
          %iq8_2 = arith.addi %qstep_base, %col34 : index
          %vq8_2 = memref.load %x[%iq8_2] : memref<2097152xf32>
          %dq8_2 = arith.subf %vq8_2, %mt3_0 : f32
          %eq8_2 = math.exp %dq8_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_2 = arith.addf %nq8_1, %eq8_2 : f32
          %iq8_3 = arith.addi %qstep_base, %col35 : index
          %vq8_3 = memref.load %x[%iq8_3] : memref<2097152xf32>
          %dq8_3 = arith.subf %vq8_3, %mt3_0 : f32
          %eq8_3 = math.exp %dq8_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_3 = arith.addf %nq8_2, %eq8_3 : f32
          %iq9_0 = arith.addi %qstep_base, %col36 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<2097152xf32>
          %dq9_0 = arith.subf %vq9_0, %mt3_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq9_1 = arith.addi %qstep_base, %col37 : index
          %vq9_1 = memref.load %x[%iq9_1] : memref<2097152xf32>
          %dq9_1 = arith.subf %vq9_1, %mt3_0 : f32
          %eq9_1 = math.exp %dq9_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_1 = arith.addf %nq9_0, %eq9_1 : f32
          %iq9_2 = arith.addi %qstep_base, %col38 : index
          %vq9_2 = memref.load %x[%iq9_2] : memref<2097152xf32>
          %dq9_2 = arith.subf %vq9_2, %mt3_0 : f32
          %eq9_2 = math.exp %dq9_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_2 = arith.addf %nq9_1, %eq9_2 : f32
          %iq9_3 = arith.addi %qstep_base, %col39 : index
          %vq9_3 = memref.load %x[%iq9_3] : memref<2097152xf32>
          %dq9_3 = arith.subf %vq9_3, %mt3_0 : f32
          %eq9_3 = math.exp %dq9_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_3 = arith.addf %nq9_2, %eq9_3 : f32
          %iq10_0 = arith.addi %qstep_base, %col40 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<2097152xf32>
          %dq10_0 = arith.subf %vq10_0, %mt3_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq10_1 = arith.addi %qstep_base, %col41 : index
          %vq10_1 = memref.load %x[%iq10_1] : memref<2097152xf32>
          %dq10_1 = arith.subf %vq10_1, %mt3_0 : f32
          %eq10_1 = math.exp %dq10_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_1 = arith.addf %nq10_0, %eq10_1 : f32
          %iq10_2 = arith.addi %qstep_base, %col42 : index
          %vq10_2 = memref.load %x[%iq10_2] : memref<2097152xf32>
          %dq10_2 = arith.subf %vq10_2, %mt3_0 : f32
          %eq10_2 = math.exp %dq10_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_2 = arith.addf %nq10_1, %eq10_2 : f32
          %iq10_3 = arith.addi %qstep_base, %col43 : index
          %vq10_3 = memref.load %x[%iq10_3] : memref<2097152xf32>
          %dq10_3 = arith.subf %vq10_3, %mt3_0 : f32
          %eq10_3 = math.exp %dq10_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_3 = arith.addf %nq10_2, %eq10_3 : f32
          %iq11_0 = arith.addi %qstep_base, %col44 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<2097152xf32>
          %dq11_0 = arith.subf %vq11_0, %mt3_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq11_1 = arith.addi %qstep_base, %col45 : index
          %vq11_1 = memref.load %x[%iq11_1] : memref<2097152xf32>
          %dq11_1 = arith.subf %vq11_1, %mt3_0 : f32
          %eq11_1 = math.exp %dq11_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_1 = arith.addf %nq11_0, %eq11_1 : f32
          %iq11_2 = arith.addi %qstep_base, %col46 : index
          %vq11_2 = memref.load %x[%iq11_2] : memref<2097152xf32>
          %dq11_2 = arith.subf %vq11_2, %mt3_0 : f32
          %eq11_2 = math.exp %dq11_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_2 = arith.addf %nq11_1, %eq11_2 : f32
          %iq11_3 = arith.addi %qstep_base, %col47 : index
          %vq11_3 = memref.load %x[%iq11_3] : memref<2097152xf32>
          %dq11_3 = arith.subf %vq11_3, %mt3_0 : f32
          %eq11_3 = math.exp %dq11_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_3 = arith.addf %nq11_2, %eq11_3 : f32
          %iq12_0 = arith.addi %qstep_base, %col48 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<2097152xf32>
          %dq12_0 = arith.subf %vq12_0, %mt3_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq12_1 = arith.addi %qstep_base, %col49 : index
          %vq12_1 = memref.load %x[%iq12_1] : memref<2097152xf32>
          %dq12_1 = arith.subf %vq12_1, %mt3_0 : f32
          %eq12_1 = math.exp %dq12_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_1 = arith.addf %nq12_0, %eq12_1 : f32
          %iq12_2 = arith.addi %qstep_base, %col50 : index
          %vq12_2 = memref.load %x[%iq12_2] : memref<2097152xf32>
          %dq12_2 = arith.subf %vq12_2, %mt3_0 : f32
          %eq12_2 = math.exp %dq12_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_2 = arith.addf %nq12_1, %eq12_2 : f32
          %iq12_3 = arith.addi %qstep_base, %col51 : index
          %vq12_3 = memref.load %x[%iq12_3] : memref<2097152xf32>
          %dq12_3 = arith.subf %vq12_3, %mt3_0 : f32
          %eq12_3 = math.exp %dq12_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_3 = arith.addf %nq12_2, %eq12_3 : f32
          %iq13_0 = arith.addi %qstep_base, %col52 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<2097152xf32>
          %dq13_0 = arith.subf %vq13_0, %mt3_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq13_1 = arith.addi %qstep_base, %col53 : index
          %vq13_1 = memref.load %x[%iq13_1] : memref<2097152xf32>
          %dq13_1 = arith.subf %vq13_1, %mt3_0 : f32
          %eq13_1 = math.exp %dq13_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_1 = arith.addf %nq13_0, %eq13_1 : f32
          %iq13_2 = arith.addi %qstep_base, %col54 : index
          %vq13_2 = memref.load %x[%iq13_2] : memref<2097152xf32>
          %dq13_2 = arith.subf %vq13_2, %mt3_0 : f32
          %eq13_2 = math.exp %dq13_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_2 = arith.addf %nq13_1, %eq13_2 : f32
          %iq13_3 = arith.addi %qstep_base, %col55 : index
          %vq13_3 = memref.load %x[%iq13_3] : memref<2097152xf32>
          %dq13_3 = arith.subf %vq13_3, %mt3_0 : f32
          %eq13_3 = math.exp %dq13_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_3 = arith.addf %nq13_2, %eq13_3 : f32
          %iq14_0 = arith.addi %qstep_base, %col56 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<2097152xf32>
          %dq14_0 = arith.subf %vq14_0, %mt3_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq14_1 = arith.addi %qstep_base, %col57 : index
          %vq14_1 = memref.load %x[%iq14_1] : memref<2097152xf32>
          %dq14_1 = arith.subf %vq14_1, %mt3_0 : f32
          %eq14_1 = math.exp %dq14_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_1 = arith.addf %nq14_0, %eq14_1 : f32
          %iq14_2 = arith.addi %qstep_base, %col58 : index
          %vq14_2 = memref.load %x[%iq14_2] : memref<2097152xf32>
          %dq14_2 = arith.subf %vq14_2, %mt3_0 : f32
          %eq14_2 = math.exp %dq14_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_2 = arith.addf %nq14_1, %eq14_2 : f32
          %iq14_3 = arith.addi %qstep_base, %col59 : index
          %vq14_3 = memref.load %x[%iq14_3] : memref<2097152xf32>
          %dq14_3 = arith.subf %vq14_3, %mt3_0 : f32
          %eq14_3 = math.exp %dq14_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_3 = arith.addf %nq14_2, %eq14_3 : f32
          %iq15_0 = arith.addi %qstep_base, %col60 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<2097152xf32>
          %dq15_0 = arith.subf %vq15_0, %mt3_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq15_1 = arith.addi %qstep_base, %col61 : index
          %vq15_1 = memref.load %x[%iq15_1] : memref<2097152xf32>
          %dq15_1 = arith.subf %vq15_1, %mt3_0 : f32
          %eq15_1 = math.exp %dq15_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_1 = arith.addf %nq15_0, %eq15_1 : f32
          %iq15_2 = arith.addi %qstep_base, %col62 : index
          %vq15_2 = memref.load %x[%iq15_2] : memref<2097152xf32>
          %dq15_2 = arith.subf %vq15_2, %mt3_0 : f32
          %eq15_2 = math.exp %dq15_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_2 = arith.addf %nq15_1, %eq15_2 : f32
          %iq15_3 = arith.addi %qstep_base, %col63 : index
          %vq15_3 = memref.load %x[%iq15_3] : memref<2097152xf32>
          %dq15_3 = arith.subf %vq15_3, %mt3_0 : f32
          %eq15_3 = math.exp %dq15_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_3 = arith.addf %nq15_2, %eq15_3 : f32
          scf.yield %nq0_3, %nq1_3, %nq2_3, %nq3_3, %nq4_3, %nq5_3, %nq6_3, %nq7_3, %nq8_3, %nq9_3, %nq10_3, %nq11_3, %nq12_3, %nq13_3, %nq14_3, %nq15_3 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s8 : f32
        %st0_1 = arith.addf %s1, %s9 : f32
        %st0_2 = arith.addf %s2, %s10 : f32
        %st0_3 = arith.addf %s3, %s11 : f32
        %st0_4 = arith.addf %s4, %s12 : f32
        %st0_5 = arith.addf %s5, %s13 : f32
        %st0_6 = arith.addf %s6, %s14 : f32
        %st0_7 = arith.addf %s7, %s15 : f32
        %st1_0 = arith.addf %st0_0, %st0_4 : f32
        %st1_1 = arith.addf %st0_1, %st0_5 : f32
        %st1_2 = arith.addf %st0_2, %st0_6 : f32
        %st1_3 = arith.addf %st0_3, %st0_7 : f32
        %st2_0 = arith.addf %st1_0, %st1_2 : f32
        %st2_1 = arith.addf %st1_1, %st1_3 : f32
        %st3_0 = arith.addf %st2_0, %st2_1 : f32
        %inverse = arith.divf %unit, %st3_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<2097152xf32>
        %difference = arith.subf %xv, %mt3_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<2097152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_row_9(%x: memref<2097152xf32>, %y: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %steps = arith.constant 2 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<2097152xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<2097152xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip0_2 = arith.addi %pstep_base, %col2 : index
          %vp0_2 = memref.load %x[%ip0_2] : memref<2097152xf32>
          %gtp0_2 = arith.cmpf ogt, %vp0_2, %np0_1 : f32
          %unp0_2 = arith.cmpf uno, %vp0_2, %vp0_2 : f32
          %orp0_2 = arith.select %gtp0_2, %vp0_2, %np0_1 : f32
          %np0_2 = arith.select %unp0_2, %vp0_2, %orp0_2 : f32
          %ip0_3 = arith.addi %pstep_base, %col3 : index
          %vp0_3 = memref.load %x[%ip0_3] : memref<2097152xf32>
          %gtp0_3 = arith.cmpf ogt, %vp0_3, %np0_2 : f32
          %unp0_3 = arith.cmpf uno, %vp0_3, %vp0_3 : f32
          %orp0_3 = arith.select %gtp0_3, %vp0_3, %np0_2 : f32
          %np0_3 = arith.select %unp0_3, %vp0_3, %orp0_3 : f32
          %ip1_0 = arith.addi %pstep_base, %col4 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<2097152xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col5 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<2097152xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip1_2 = arith.addi %pstep_base, %col6 : index
          %vp1_2 = memref.load %x[%ip1_2] : memref<2097152xf32>
          %gtp1_2 = arith.cmpf ogt, %vp1_2, %np1_1 : f32
          %unp1_2 = arith.cmpf uno, %vp1_2, %vp1_2 : f32
          %orp1_2 = arith.select %gtp1_2, %vp1_2, %np1_1 : f32
          %np1_2 = arith.select %unp1_2, %vp1_2, %orp1_2 : f32
          %ip1_3 = arith.addi %pstep_base, %col7 : index
          %vp1_3 = memref.load %x[%ip1_3] : memref<2097152xf32>
          %gtp1_3 = arith.cmpf ogt, %vp1_3, %np1_2 : f32
          %unp1_3 = arith.cmpf uno, %vp1_3, %vp1_3 : f32
          %orp1_3 = arith.select %gtp1_3, %vp1_3, %np1_2 : f32
          %np1_3 = arith.select %unp1_3, %vp1_3, %orp1_3 : f32
          %ip2_0 = arith.addi %pstep_base, %col8 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<2097152xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col9 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<2097152xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip2_2 = arith.addi %pstep_base, %col10 : index
          %vp2_2 = memref.load %x[%ip2_2] : memref<2097152xf32>
          %gtp2_2 = arith.cmpf ogt, %vp2_2, %np2_1 : f32
          %unp2_2 = arith.cmpf uno, %vp2_2, %vp2_2 : f32
          %orp2_2 = arith.select %gtp2_2, %vp2_2, %np2_1 : f32
          %np2_2 = arith.select %unp2_2, %vp2_2, %orp2_2 : f32
          %ip2_3 = arith.addi %pstep_base, %col11 : index
          %vp2_3 = memref.load %x[%ip2_3] : memref<2097152xf32>
          %gtp2_3 = arith.cmpf ogt, %vp2_3, %np2_2 : f32
          %unp2_3 = arith.cmpf uno, %vp2_3, %vp2_3 : f32
          %orp2_3 = arith.select %gtp2_3, %vp2_3, %np2_2 : f32
          %np2_3 = arith.select %unp2_3, %vp2_3, %orp2_3 : f32
          %ip3_0 = arith.addi %pstep_base, %col12 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<2097152xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col13 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<2097152xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip3_2 = arith.addi %pstep_base, %col14 : index
          %vp3_2 = memref.load %x[%ip3_2] : memref<2097152xf32>
          %gtp3_2 = arith.cmpf ogt, %vp3_2, %np3_1 : f32
          %unp3_2 = arith.cmpf uno, %vp3_2, %vp3_2 : f32
          %orp3_2 = arith.select %gtp3_2, %vp3_2, %np3_1 : f32
          %np3_2 = arith.select %unp3_2, %vp3_2, %orp3_2 : f32
          %ip3_3 = arith.addi %pstep_base, %col15 : index
          %vp3_3 = memref.load %x[%ip3_3] : memref<2097152xf32>
          %gtp3_3 = arith.cmpf ogt, %vp3_3, %np3_2 : f32
          %unp3_3 = arith.cmpf uno, %vp3_3, %vp3_3 : f32
          %orp3_3 = arith.select %gtp3_3, %vp3_3, %np3_2 : f32
          %np3_3 = arith.select %unp3_3, %vp3_3, %orp3_3 : f32
          %ip4_0 = arith.addi %pstep_base, %col16 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<2097152xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip4_1 = arith.addi %pstep_base, %col17 : index
          %vp4_1 = memref.load %x[%ip4_1] : memref<2097152xf32>
          %gtp4_1 = arith.cmpf ogt, %vp4_1, %np4_0 : f32
          %unp4_1 = arith.cmpf uno, %vp4_1, %vp4_1 : f32
          %orp4_1 = arith.select %gtp4_1, %vp4_1, %np4_0 : f32
          %np4_1 = arith.select %unp4_1, %vp4_1, %orp4_1 : f32
          %ip4_2 = arith.addi %pstep_base, %col18 : index
          %vp4_2 = memref.load %x[%ip4_2] : memref<2097152xf32>
          %gtp4_2 = arith.cmpf ogt, %vp4_2, %np4_1 : f32
          %unp4_2 = arith.cmpf uno, %vp4_2, %vp4_2 : f32
          %orp4_2 = arith.select %gtp4_2, %vp4_2, %np4_1 : f32
          %np4_2 = arith.select %unp4_2, %vp4_2, %orp4_2 : f32
          %ip4_3 = arith.addi %pstep_base, %col19 : index
          %vp4_3 = memref.load %x[%ip4_3] : memref<2097152xf32>
          %gtp4_3 = arith.cmpf ogt, %vp4_3, %np4_2 : f32
          %unp4_3 = arith.cmpf uno, %vp4_3, %vp4_3 : f32
          %orp4_3 = arith.select %gtp4_3, %vp4_3, %np4_2 : f32
          %np4_3 = arith.select %unp4_3, %vp4_3, %orp4_3 : f32
          %ip5_0 = arith.addi %pstep_base, %col20 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<2097152xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip5_1 = arith.addi %pstep_base, %col21 : index
          %vp5_1 = memref.load %x[%ip5_1] : memref<2097152xf32>
          %gtp5_1 = arith.cmpf ogt, %vp5_1, %np5_0 : f32
          %unp5_1 = arith.cmpf uno, %vp5_1, %vp5_1 : f32
          %orp5_1 = arith.select %gtp5_1, %vp5_1, %np5_0 : f32
          %np5_1 = arith.select %unp5_1, %vp5_1, %orp5_1 : f32
          %ip5_2 = arith.addi %pstep_base, %col22 : index
          %vp5_2 = memref.load %x[%ip5_2] : memref<2097152xf32>
          %gtp5_2 = arith.cmpf ogt, %vp5_2, %np5_1 : f32
          %unp5_2 = arith.cmpf uno, %vp5_2, %vp5_2 : f32
          %orp5_2 = arith.select %gtp5_2, %vp5_2, %np5_1 : f32
          %np5_2 = arith.select %unp5_2, %vp5_2, %orp5_2 : f32
          %ip5_3 = arith.addi %pstep_base, %col23 : index
          %vp5_3 = memref.load %x[%ip5_3] : memref<2097152xf32>
          %gtp5_3 = arith.cmpf ogt, %vp5_3, %np5_2 : f32
          %unp5_3 = arith.cmpf uno, %vp5_3, %vp5_3 : f32
          %orp5_3 = arith.select %gtp5_3, %vp5_3, %np5_2 : f32
          %np5_3 = arith.select %unp5_3, %vp5_3, %orp5_3 : f32
          %ip6_0 = arith.addi %pstep_base, %col24 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<2097152xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip6_1 = arith.addi %pstep_base, %col25 : index
          %vp6_1 = memref.load %x[%ip6_1] : memref<2097152xf32>
          %gtp6_1 = arith.cmpf ogt, %vp6_1, %np6_0 : f32
          %unp6_1 = arith.cmpf uno, %vp6_1, %vp6_1 : f32
          %orp6_1 = arith.select %gtp6_1, %vp6_1, %np6_0 : f32
          %np6_1 = arith.select %unp6_1, %vp6_1, %orp6_1 : f32
          %ip6_2 = arith.addi %pstep_base, %col26 : index
          %vp6_2 = memref.load %x[%ip6_2] : memref<2097152xf32>
          %gtp6_2 = arith.cmpf ogt, %vp6_2, %np6_1 : f32
          %unp6_2 = arith.cmpf uno, %vp6_2, %vp6_2 : f32
          %orp6_2 = arith.select %gtp6_2, %vp6_2, %np6_1 : f32
          %np6_2 = arith.select %unp6_2, %vp6_2, %orp6_2 : f32
          %ip6_3 = arith.addi %pstep_base, %col27 : index
          %vp6_3 = memref.load %x[%ip6_3] : memref<2097152xf32>
          %gtp6_3 = arith.cmpf ogt, %vp6_3, %np6_2 : f32
          %unp6_3 = arith.cmpf uno, %vp6_3, %vp6_3 : f32
          %orp6_3 = arith.select %gtp6_3, %vp6_3, %np6_2 : f32
          %np6_3 = arith.select %unp6_3, %vp6_3, %orp6_3 : f32
          %ip7_0 = arith.addi %pstep_base, %col28 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<2097152xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip7_1 = arith.addi %pstep_base, %col29 : index
          %vp7_1 = memref.load %x[%ip7_1] : memref<2097152xf32>
          %gtp7_1 = arith.cmpf ogt, %vp7_1, %np7_0 : f32
          %unp7_1 = arith.cmpf uno, %vp7_1, %vp7_1 : f32
          %orp7_1 = arith.select %gtp7_1, %vp7_1, %np7_0 : f32
          %np7_1 = arith.select %unp7_1, %vp7_1, %orp7_1 : f32
          %ip7_2 = arith.addi %pstep_base, %col30 : index
          %vp7_2 = memref.load %x[%ip7_2] : memref<2097152xf32>
          %gtp7_2 = arith.cmpf ogt, %vp7_2, %np7_1 : f32
          %unp7_2 = arith.cmpf uno, %vp7_2, %vp7_2 : f32
          %orp7_2 = arith.select %gtp7_2, %vp7_2, %np7_1 : f32
          %np7_2 = arith.select %unp7_2, %vp7_2, %orp7_2 : f32
          %ip7_3 = arith.addi %pstep_base, %col31 : index
          %vp7_3 = memref.load %x[%ip7_3] : memref<2097152xf32>
          %gtp7_3 = arith.cmpf ogt, %vp7_3, %np7_2 : f32
          %unp7_3 = arith.cmpf uno, %vp7_3, %vp7_3 : f32
          %orp7_3 = arith.select %gtp7_3, %vp7_3, %np7_2 : f32
          %np7_3 = arith.select %unp7_3, %vp7_3, %orp7_3 : f32
          scf.yield %np0_3, %np1_3, %np2_3, %np3_3, %np4_3, %np5_3, %np6_3, %np7_3 : f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m4, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m4, %m4 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m4, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m4, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m5, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m5, %m5 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m5, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m5, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m6, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m6, %m6 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m6, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m6, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m7, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m7, %m7 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m7, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m7, %ormt0_3 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_2, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_2, %mt0_2 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_2, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_2, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_3, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_3, %mt0_3 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_3, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_3, %ormt1_1 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_1, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_1, %mt1_1 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_1, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_1, %ormt2_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<2097152xf32>
          %dq0_0 = arith.subf %vq0_0, %mt2_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<2097152xf32>
          %dq0_1 = arith.subf %vq0_1, %mt2_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq0_2 = arith.addi %qstep_base, %col2 : index
          %vq0_2 = memref.load %x[%iq0_2] : memref<2097152xf32>
          %dq0_2 = arith.subf %vq0_2, %mt2_0 : f32
          %eq0_2 = math.exp %dq0_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_2 = arith.addf %nq0_1, %eq0_2 : f32
          %iq0_3 = arith.addi %qstep_base, %col3 : index
          %vq0_3 = memref.load %x[%iq0_3] : memref<2097152xf32>
          %dq0_3 = arith.subf %vq0_3, %mt2_0 : f32
          %eq0_3 = math.exp %dq0_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_3 = arith.addf %nq0_2, %eq0_3 : f32
          %iq1_0 = arith.addi %qstep_base, %col4 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<2097152xf32>
          %dq1_0 = arith.subf %vq1_0, %mt2_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col5 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<2097152xf32>
          %dq1_1 = arith.subf %vq1_1, %mt2_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq1_2 = arith.addi %qstep_base, %col6 : index
          %vq1_2 = memref.load %x[%iq1_2] : memref<2097152xf32>
          %dq1_2 = arith.subf %vq1_2, %mt2_0 : f32
          %eq1_2 = math.exp %dq1_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_2 = arith.addf %nq1_1, %eq1_2 : f32
          %iq1_3 = arith.addi %qstep_base, %col7 : index
          %vq1_3 = memref.load %x[%iq1_3] : memref<2097152xf32>
          %dq1_3 = arith.subf %vq1_3, %mt2_0 : f32
          %eq1_3 = math.exp %dq1_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_3 = arith.addf %nq1_2, %eq1_3 : f32
          %iq2_0 = arith.addi %qstep_base, %col8 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<2097152xf32>
          %dq2_0 = arith.subf %vq2_0, %mt2_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col9 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<2097152xf32>
          %dq2_1 = arith.subf %vq2_1, %mt2_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq2_2 = arith.addi %qstep_base, %col10 : index
          %vq2_2 = memref.load %x[%iq2_2] : memref<2097152xf32>
          %dq2_2 = arith.subf %vq2_2, %mt2_0 : f32
          %eq2_2 = math.exp %dq2_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_2 = arith.addf %nq2_1, %eq2_2 : f32
          %iq2_3 = arith.addi %qstep_base, %col11 : index
          %vq2_3 = memref.load %x[%iq2_3] : memref<2097152xf32>
          %dq2_3 = arith.subf %vq2_3, %mt2_0 : f32
          %eq2_3 = math.exp %dq2_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_3 = arith.addf %nq2_2, %eq2_3 : f32
          %iq3_0 = arith.addi %qstep_base, %col12 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<2097152xf32>
          %dq3_0 = arith.subf %vq3_0, %mt2_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col13 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<2097152xf32>
          %dq3_1 = arith.subf %vq3_1, %mt2_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq3_2 = arith.addi %qstep_base, %col14 : index
          %vq3_2 = memref.load %x[%iq3_2] : memref<2097152xf32>
          %dq3_2 = arith.subf %vq3_2, %mt2_0 : f32
          %eq3_2 = math.exp %dq3_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_2 = arith.addf %nq3_1, %eq3_2 : f32
          %iq3_3 = arith.addi %qstep_base, %col15 : index
          %vq3_3 = memref.load %x[%iq3_3] : memref<2097152xf32>
          %dq3_3 = arith.subf %vq3_3, %mt2_0 : f32
          %eq3_3 = math.exp %dq3_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_3 = arith.addf %nq3_2, %eq3_3 : f32
          %iq4_0 = arith.addi %qstep_base, %col16 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<2097152xf32>
          %dq4_0 = arith.subf %vq4_0, %mt2_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq4_1 = arith.addi %qstep_base, %col17 : index
          %vq4_1 = memref.load %x[%iq4_1] : memref<2097152xf32>
          %dq4_1 = arith.subf %vq4_1, %mt2_0 : f32
          %eq4_1 = math.exp %dq4_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_1 = arith.addf %nq4_0, %eq4_1 : f32
          %iq4_2 = arith.addi %qstep_base, %col18 : index
          %vq4_2 = memref.load %x[%iq4_2] : memref<2097152xf32>
          %dq4_2 = arith.subf %vq4_2, %mt2_0 : f32
          %eq4_2 = math.exp %dq4_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_2 = arith.addf %nq4_1, %eq4_2 : f32
          %iq4_3 = arith.addi %qstep_base, %col19 : index
          %vq4_3 = memref.load %x[%iq4_3] : memref<2097152xf32>
          %dq4_3 = arith.subf %vq4_3, %mt2_0 : f32
          %eq4_3 = math.exp %dq4_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_3 = arith.addf %nq4_2, %eq4_3 : f32
          %iq5_0 = arith.addi %qstep_base, %col20 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<2097152xf32>
          %dq5_0 = arith.subf %vq5_0, %mt2_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq5_1 = arith.addi %qstep_base, %col21 : index
          %vq5_1 = memref.load %x[%iq5_1] : memref<2097152xf32>
          %dq5_1 = arith.subf %vq5_1, %mt2_0 : f32
          %eq5_1 = math.exp %dq5_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_1 = arith.addf %nq5_0, %eq5_1 : f32
          %iq5_2 = arith.addi %qstep_base, %col22 : index
          %vq5_2 = memref.load %x[%iq5_2] : memref<2097152xf32>
          %dq5_2 = arith.subf %vq5_2, %mt2_0 : f32
          %eq5_2 = math.exp %dq5_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_2 = arith.addf %nq5_1, %eq5_2 : f32
          %iq5_3 = arith.addi %qstep_base, %col23 : index
          %vq5_3 = memref.load %x[%iq5_3] : memref<2097152xf32>
          %dq5_3 = arith.subf %vq5_3, %mt2_0 : f32
          %eq5_3 = math.exp %dq5_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_3 = arith.addf %nq5_2, %eq5_3 : f32
          %iq6_0 = arith.addi %qstep_base, %col24 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<2097152xf32>
          %dq6_0 = arith.subf %vq6_0, %mt2_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq6_1 = arith.addi %qstep_base, %col25 : index
          %vq6_1 = memref.load %x[%iq6_1] : memref<2097152xf32>
          %dq6_1 = arith.subf %vq6_1, %mt2_0 : f32
          %eq6_1 = math.exp %dq6_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_1 = arith.addf %nq6_0, %eq6_1 : f32
          %iq6_2 = arith.addi %qstep_base, %col26 : index
          %vq6_2 = memref.load %x[%iq6_2] : memref<2097152xf32>
          %dq6_2 = arith.subf %vq6_2, %mt2_0 : f32
          %eq6_2 = math.exp %dq6_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_2 = arith.addf %nq6_1, %eq6_2 : f32
          %iq6_3 = arith.addi %qstep_base, %col27 : index
          %vq6_3 = memref.load %x[%iq6_3] : memref<2097152xf32>
          %dq6_3 = arith.subf %vq6_3, %mt2_0 : f32
          %eq6_3 = math.exp %dq6_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_3 = arith.addf %nq6_2, %eq6_3 : f32
          %iq7_0 = arith.addi %qstep_base, %col28 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<2097152xf32>
          %dq7_0 = arith.subf %vq7_0, %mt2_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq7_1 = arith.addi %qstep_base, %col29 : index
          %vq7_1 = memref.load %x[%iq7_1] : memref<2097152xf32>
          %dq7_1 = arith.subf %vq7_1, %mt2_0 : f32
          %eq7_1 = math.exp %dq7_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_1 = arith.addf %nq7_0, %eq7_1 : f32
          %iq7_2 = arith.addi %qstep_base, %col30 : index
          %vq7_2 = memref.load %x[%iq7_2] : memref<2097152xf32>
          %dq7_2 = arith.subf %vq7_2, %mt2_0 : f32
          %eq7_2 = math.exp %dq7_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_2 = arith.addf %nq7_1, %eq7_2 : f32
          %iq7_3 = arith.addi %qstep_base, %col31 : index
          %vq7_3 = memref.load %x[%iq7_3] : memref<2097152xf32>
          %dq7_3 = arith.subf %vq7_3, %mt2_0 : f32
          %eq7_3 = math.exp %dq7_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_3 = arith.addf %nq7_2, %eq7_3 : f32
          scf.yield %nq0_3, %nq1_3, %nq2_3, %nq3_3, %nq4_3, %nq5_3, %nq6_3, %nq7_3 : f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s4 : f32
        %st0_1 = arith.addf %s1, %s5 : f32
        %st0_2 = arith.addf %s2, %s6 : f32
        %st0_3 = arith.addf %s3, %s7 : f32
        %st1_0 = arith.addf %st0_0, %st0_2 : f32
        %st1_1 = arith.addf %st0_1, %st0_3 : f32
        %st2_0 = arith.addf %st1_0, %st1_1 : f32
        %inverse = arith.divf %unit, %st2_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<2097152xf32>
        %difference = arith.subf %xv, %mt2_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<2097152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tconv_weight_0(%weight: memref<524288xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c512 : index
      %r = arith.divui %i, %c512 : index
      %im = arith.muli %ic, %c1024 : index
      %src = arith.addi %im, %r : index
      %v = memref.load %weight[%src] : memref<524288xf32>
      memref.store %v, %output[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched_0(%a: memref<524288xf32>, %b: memref<2097152xf32>, %c: memref<4194304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 512 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 262144 : index
    %sa = arith.constant 0 : index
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
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<524288xf32>
          %bv = memref.load %b[%b_index] : memref<2097152xf32>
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
        memref.store %dot, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tconv_gather_0(%ws: memref<4194304xf32>, %bias: memref<256xf32>, %output: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c16 = arith.constant 16 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c1024 = arith.constant 1024 : index
    %c512 = arith.constant 512 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %ox = arith.remui %i, %c128 : index
      %r0 = arith.divui %i, %c128 : index
      %oy = arith.remui %r0, %c16 : index
      %r1 = arith.divui %r0, %c16 : index
      %oc = arith.remui %r1, %c256 : index
      %n = arith.divui %r1, %c256 : index
      %y = arith.divui %oy, %c2 : index
      %a = arith.remui %oy, %c2 : index
      %x = arith.divui %ox, %c2 : index
      %b = arith.remui %ox, %c2 : index
      %t0 = arith.muli %oc, %c2 : index
      %t1 = arith.addi %t0, %a : index
      %t2 = arith.muli %t1, %c2 : index
      %t3 = arith.addi %t2, %b : index
      %nb = arith.muli %n, %c1024 : index
      %row = arith.addi %nb, %t3 : index
      %rp = arith.muli %row, %c512 : index
      %yw = arith.muli %y, %c64 : index
      %s0 = arith.addi %rp, %yw : index
      %src = arith.addi %s0, %x : index
      %v = memref.load %ws[%src] : memref<4194304xf32>
      %bv = memref.load %bias[%oc] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_0(%in_0: memref<4194304xf32>, %in_1: memref<4194304xf32>, %output: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1048576 = arith.constant 1048576 : index
    %c2048 = arith.constant 2048 : index
    %c512 = arith.constant 512 : index
    %c256 = arith.constant 256 : index
    %c524288 = arith.constant 524288 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1048576 : index
      %cr = arith.divui %i, %c2048 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c2048 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c2048 : index
      %qb0 = arith.muli %q, %c524288 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<4194304xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c256 : index
      %cb1 = arith.muli %lc1, %c2048 : index
      %qb1 = arith.muli %q, %c524288 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<4194304xf32>
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc_5(%input: memref<8388608xf32>, %nhwc: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 2048 : index
    %bstride = arith.constant 1048576 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 512 : index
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
          %x = memref.load %input[%addr] : memref<8388608xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_5(%x: memref<8388608xf32>, %col: memref<75497472xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c3 = arith.constant 3 : index
    %c16 = arith.constant 16 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c17 = arith.constant 17 : index
    %c15 = arith.constant 15 : index
    %c129 = arith.constant 129 : index
    %c127 = arith.constant 127 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c128 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c128 : index
      %r3 = arith.divui %r2, %c128 : index
      %oy = arith.remui %r3, %c16 : index
      %nb_raw = arith.divui %r3, %c16 : index
      %nb = arith.remui %nb_raw, %c8 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c17 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c15 : index
      %iy = arith.remui %sy, %c16 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c129 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c127 : index
      %ix = arith.remui %sx, %c128 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c16 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c128 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c512 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<8388608xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<75497472xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_5(%w: memref<1179648xf32>, %out: memref<1179648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<1179648xf32>
      memref.store %wl, %out[%i] : memref<1179648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_0(%a: memref<75497472xf32>, %b: memref<1179648xf32>, %c: memref<4194304xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4608 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 4608 : index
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
          %av = memref.load %a[%a_index] : memref<75497472xf32>
          %bv = memref.load %b[%b_index] : memref<1179648xf32>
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
        %e_b = memref.load %bias[%column] : memref<256xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tconv_weight_1(%weight: memref<131072xf32>, %output: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c256 : index
      %r = arith.divui %i, %c256 : index
      %im = arith.muli %ic, %c512 : index
      %src = arith.addi %im, %r : index
      %v = memref.load %weight[%src] : memref<131072xf32>
      memref.store %v, %output[%i] : memref<131072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched_1(%a: memref<131072xf32>, %b: memref<4194304xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 2048 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 524288 : index
    %sa = arith.constant 0 : index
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
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<131072xf32>
          %bv = memref.load %b[%b_index] : memref<4194304xf32>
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
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tconv_gather_1(%ws: memref<8388608xf32>, %bias: memref<128xf32>, %output: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %c128 = arith.constant 128 : index
    %c2 = arith.constant 2 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %ox = arith.remui %i, %c256 : index
      %r0 = arith.divui %i, %c256 : index
      %oy = arith.remui %r0, %c32 : index
      %r1 = arith.divui %r0, %c32 : index
      %oc = arith.remui %r1, %c128 : index
      %n = arith.divui %r1, %c128 : index
      %y = arith.divui %oy, %c2 : index
      %a = arith.remui %oy, %c2 : index
      %x = arith.divui %ox, %c2 : index
      %b = arith.remui %ox, %c2 : index
      %t0 = arith.muli %oc, %c2 : index
      %t1 = arith.addi %t0, %a : index
      %t2 = arith.muli %t1, %c2 : index
      %t3 = arith.addi %t2, %b : index
      %nb = arith.muli %n, %c512 : index
      %row = arith.addi %nb, %t3 : index
      %rp = arith.muli %row, %c2048 : index
      %yw = arith.muli %y, %c128 : index
      %s0 = arith.addi %rp, %yw : index
      %src = arith.addi %s0, %x : index
      %v = memref.load %ws[%src] : memref<8388608xf32>
      %bv = memref.load %bias[%oc] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_1(%in_0: memref<8388608xf32>, %in_1: memref<8388608xf32>, %output: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2097152 = arith.constant 2097152 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c1048576 = arith.constant 1048576 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2097152 : index
      %cr = arith.divui %i, %c8192 : index
      %c = arith.remui %cr, %c256 : index
      %r = arith.remui %i, %c8192 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c8192 : index
      %qb0 = arith.muli %q, %c1048576 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<8388608xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c128 : index
      %cb1 = arith.muli %lc1, %c8192 : index
      %qb1 = arith.muli %q, %c1048576 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<8388608xf32>
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<16777216xf32>, %weight: memref<294912xf32>, %output: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 8192 : index
    %batch_stride = arith.constant 2097152 : index
    %out_length = arith.constant 8192 : index
    %terms = arith.constant 2304 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 256 : index
    %stride_h = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 32 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 31 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 256 : index
    %extent_w = arith.constant 256 : index
    %shift_w = arith.constant 255 : index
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
          %x = memref.load %input[%address] : memref<16777216xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_10(%x: memref<8388608xf32>, %y: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 256 : index
    %steps = arith.constant 8 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15, %m16, %m17, %m18, %m19, %m20, %m21, %m22, %m23, %m24, %m25, %m26, %m27, %m28, %m29, %m30, %m31 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity, %a16 = %negative_infinity, %a17 = %negative_infinity, %a18 = %negative_infinity, %a19 = %negative_infinity, %a20 = %negative_infinity, %a21 = %negative_infinity, %a22 = %negative_infinity, %a23 = %negative_infinity, %a24 = %negative_infinity, %a25 = %negative_infinity, %a26 = %negative_infinity, %a27 = %negative_infinity, %a28 = %negative_infinity, %a29 = %negative_infinity, %a30 = %negative_infinity, %a31 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<8388608xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<8388608xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<8388608xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<8388608xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<8388608xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<8388608xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<8388608xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<8388608xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip8_0 = arith.addi %pstep_base, %col8 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<8388608xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip9_0 = arith.addi %pstep_base, %col9 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<8388608xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip10_0 = arith.addi %pstep_base, %col10 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<8388608xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip11_0 = arith.addi %pstep_base, %col11 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<8388608xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip12_0 = arith.addi %pstep_base, %col12 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<8388608xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip13_0 = arith.addi %pstep_base, %col13 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<8388608xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip14_0 = arith.addi %pstep_base, %col14 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<8388608xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip15_0 = arith.addi %pstep_base, %col15 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<8388608xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip16_0 = arith.addi %pstep_base, %col16 : index
          %vp16_0 = memref.load %x[%ip16_0] : memref<8388608xf32>
          %gtp16_0 = arith.cmpf ogt, %vp16_0, %a16 : f32
          %unp16_0 = arith.cmpf uno, %vp16_0, %vp16_0 : f32
          %orp16_0 = arith.select %gtp16_0, %vp16_0, %a16 : f32
          %np16_0 = arith.select %unp16_0, %vp16_0, %orp16_0 : f32
          %ip17_0 = arith.addi %pstep_base, %col17 : index
          %vp17_0 = memref.load %x[%ip17_0] : memref<8388608xf32>
          %gtp17_0 = arith.cmpf ogt, %vp17_0, %a17 : f32
          %unp17_0 = arith.cmpf uno, %vp17_0, %vp17_0 : f32
          %orp17_0 = arith.select %gtp17_0, %vp17_0, %a17 : f32
          %np17_0 = arith.select %unp17_0, %vp17_0, %orp17_0 : f32
          %ip18_0 = arith.addi %pstep_base, %col18 : index
          %vp18_0 = memref.load %x[%ip18_0] : memref<8388608xf32>
          %gtp18_0 = arith.cmpf ogt, %vp18_0, %a18 : f32
          %unp18_0 = arith.cmpf uno, %vp18_0, %vp18_0 : f32
          %orp18_0 = arith.select %gtp18_0, %vp18_0, %a18 : f32
          %np18_0 = arith.select %unp18_0, %vp18_0, %orp18_0 : f32
          %ip19_0 = arith.addi %pstep_base, %col19 : index
          %vp19_0 = memref.load %x[%ip19_0] : memref<8388608xf32>
          %gtp19_0 = arith.cmpf ogt, %vp19_0, %a19 : f32
          %unp19_0 = arith.cmpf uno, %vp19_0, %vp19_0 : f32
          %orp19_0 = arith.select %gtp19_0, %vp19_0, %a19 : f32
          %np19_0 = arith.select %unp19_0, %vp19_0, %orp19_0 : f32
          %ip20_0 = arith.addi %pstep_base, %col20 : index
          %vp20_0 = memref.load %x[%ip20_0] : memref<8388608xf32>
          %gtp20_0 = arith.cmpf ogt, %vp20_0, %a20 : f32
          %unp20_0 = arith.cmpf uno, %vp20_0, %vp20_0 : f32
          %orp20_0 = arith.select %gtp20_0, %vp20_0, %a20 : f32
          %np20_0 = arith.select %unp20_0, %vp20_0, %orp20_0 : f32
          %ip21_0 = arith.addi %pstep_base, %col21 : index
          %vp21_0 = memref.load %x[%ip21_0] : memref<8388608xf32>
          %gtp21_0 = arith.cmpf ogt, %vp21_0, %a21 : f32
          %unp21_0 = arith.cmpf uno, %vp21_0, %vp21_0 : f32
          %orp21_0 = arith.select %gtp21_0, %vp21_0, %a21 : f32
          %np21_0 = arith.select %unp21_0, %vp21_0, %orp21_0 : f32
          %ip22_0 = arith.addi %pstep_base, %col22 : index
          %vp22_0 = memref.load %x[%ip22_0] : memref<8388608xf32>
          %gtp22_0 = arith.cmpf ogt, %vp22_0, %a22 : f32
          %unp22_0 = arith.cmpf uno, %vp22_0, %vp22_0 : f32
          %orp22_0 = arith.select %gtp22_0, %vp22_0, %a22 : f32
          %np22_0 = arith.select %unp22_0, %vp22_0, %orp22_0 : f32
          %ip23_0 = arith.addi %pstep_base, %col23 : index
          %vp23_0 = memref.load %x[%ip23_0] : memref<8388608xf32>
          %gtp23_0 = arith.cmpf ogt, %vp23_0, %a23 : f32
          %unp23_0 = arith.cmpf uno, %vp23_0, %vp23_0 : f32
          %orp23_0 = arith.select %gtp23_0, %vp23_0, %a23 : f32
          %np23_0 = arith.select %unp23_0, %vp23_0, %orp23_0 : f32
          %ip24_0 = arith.addi %pstep_base, %col24 : index
          %vp24_0 = memref.load %x[%ip24_0] : memref<8388608xf32>
          %gtp24_0 = arith.cmpf ogt, %vp24_0, %a24 : f32
          %unp24_0 = arith.cmpf uno, %vp24_0, %vp24_0 : f32
          %orp24_0 = arith.select %gtp24_0, %vp24_0, %a24 : f32
          %np24_0 = arith.select %unp24_0, %vp24_0, %orp24_0 : f32
          %ip25_0 = arith.addi %pstep_base, %col25 : index
          %vp25_0 = memref.load %x[%ip25_0] : memref<8388608xf32>
          %gtp25_0 = arith.cmpf ogt, %vp25_0, %a25 : f32
          %unp25_0 = arith.cmpf uno, %vp25_0, %vp25_0 : f32
          %orp25_0 = arith.select %gtp25_0, %vp25_0, %a25 : f32
          %np25_0 = arith.select %unp25_0, %vp25_0, %orp25_0 : f32
          %ip26_0 = arith.addi %pstep_base, %col26 : index
          %vp26_0 = memref.load %x[%ip26_0] : memref<8388608xf32>
          %gtp26_0 = arith.cmpf ogt, %vp26_0, %a26 : f32
          %unp26_0 = arith.cmpf uno, %vp26_0, %vp26_0 : f32
          %orp26_0 = arith.select %gtp26_0, %vp26_0, %a26 : f32
          %np26_0 = arith.select %unp26_0, %vp26_0, %orp26_0 : f32
          %ip27_0 = arith.addi %pstep_base, %col27 : index
          %vp27_0 = memref.load %x[%ip27_0] : memref<8388608xf32>
          %gtp27_0 = arith.cmpf ogt, %vp27_0, %a27 : f32
          %unp27_0 = arith.cmpf uno, %vp27_0, %vp27_0 : f32
          %orp27_0 = arith.select %gtp27_0, %vp27_0, %a27 : f32
          %np27_0 = arith.select %unp27_0, %vp27_0, %orp27_0 : f32
          %ip28_0 = arith.addi %pstep_base, %col28 : index
          %vp28_0 = memref.load %x[%ip28_0] : memref<8388608xf32>
          %gtp28_0 = arith.cmpf ogt, %vp28_0, %a28 : f32
          %unp28_0 = arith.cmpf uno, %vp28_0, %vp28_0 : f32
          %orp28_0 = arith.select %gtp28_0, %vp28_0, %a28 : f32
          %np28_0 = arith.select %unp28_0, %vp28_0, %orp28_0 : f32
          %ip29_0 = arith.addi %pstep_base, %col29 : index
          %vp29_0 = memref.load %x[%ip29_0] : memref<8388608xf32>
          %gtp29_0 = arith.cmpf ogt, %vp29_0, %a29 : f32
          %unp29_0 = arith.cmpf uno, %vp29_0, %vp29_0 : f32
          %orp29_0 = arith.select %gtp29_0, %vp29_0, %a29 : f32
          %np29_0 = arith.select %unp29_0, %vp29_0, %orp29_0 : f32
          %ip30_0 = arith.addi %pstep_base, %col30 : index
          %vp30_0 = memref.load %x[%ip30_0] : memref<8388608xf32>
          %gtp30_0 = arith.cmpf ogt, %vp30_0, %a30 : f32
          %unp30_0 = arith.cmpf uno, %vp30_0, %vp30_0 : f32
          %orp30_0 = arith.select %gtp30_0, %vp30_0, %a30 : f32
          %np30_0 = arith.select %unp30_0, %vp30_0, %orp30_0 : f32
          %ip31_0 = arith.addi %pstep_base, %col31 : index
          %vp31_0 = memref.load %x[%ip31_0] : memref<8388608xf32>
          %gtp31_0 = arith.cmpf ogt, %vp31_0, %a31 : f32
          %unp31_0 = arith.cmpf uno, %vp31_0, %vp31_0 : f32
          %orp31_0 = arith.select %gtp31_0, %vp31_0, %a31 : f32
          %np31_0 = arith.select %unp31_0, %vp31_0, %orp31_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0, %np8_0, %np9_0, %np10_0, %np11_0, %np12_0, %np13_0, %np14_0, %np15_0, %np16_0, %np17_0, %np18_0, %np19_0, %np20_0, %np21_0, %np22_0, %np23_0, %np24_0, %np25_0, %np26_0, %np27_0, %np28_0, %np29_0, %np30_0, %np31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m16, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m16, %m16 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m16, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m16, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m17, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m17, %m17 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m17, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m17, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m18, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m18, %m18 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m18, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m18, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m19, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m19, %m19 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m19, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m19, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m20, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m20, %m20 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m20, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m20, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m21, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m21, %m21 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m21, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m21, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m22, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m22, %m22 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m22, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m22, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m23, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m23, %m23 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m23, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m23, %ormt0_7 : f32
        %gtmt0_8 = arith.cmpf ogt, %m24, %m8 : f32
        %unmt0_8 = arith.cmpf uno, %m24, %m24 : f32
        %ormt0_8 = arith.select %gtmt0_8, %m24, %m8 : f32
        %mt0_8 = arith.select %unmt0_8, %m24, %ormt0_8 : f32
        %gtmt0_9 = arith.cmpf ogt, %m25, %m9 : f32
        %unmt0_9 = arith.cmpf uno, %m25, %m25 : f32
        %ormt0_9 = arith.select %gtmt0_9, %m25, %m9 : f32
        %mt0_9 = arith.select %unmt0_9, %m25, %ormt0_9 : f32
        %gtmt0_10 = arith.cmpf ogt, %m26, %m10 : f32
        %unmt0_10 = arith.cmpf uno, %m26, %m26 : f32
        %ormt0_10 = arith.select %gtmt0_10, %m26, %m10 : f32
        %mt0_10 = arith.select %unmt0_10, %m26, %ormt0_10 : f32
        %gtmt0_11 = arith.cmpf ogt, %m27, %m11 : f32
        %unmt0_11 = arith.cmpf uno, %m27, %m27 : f32
        %ormt0_11 = arith.select %gtmt0_11, %m27, %m11 : f32
        %mt0_11 = arith.select %unmt0_11, %m27, %ormt0_11 : f32
        %gtmt0_12 = arith.cmpf ogt, %m28, %m12 : f32
        %unmt0_12 = arith.cmpf uno, %m28, %m28 : f32
        %ormt0_12 = arith.select %gtmt0_12, %m28, %m12 : f32
        %mt0_12 = arith.select %unmt0_12, %m28, %ormt0_12 : f32
        %gtmt0_13 = arith.cmpf ogt, %m29, %m13 : f32
        %unmt0_13 = arith.cmpf uno, %m29, %m29 : f32
        %ormt0_13 = arith.select %gtmt0_13, %m29, %m13 : f32
        %mt0_13 = arith.select %unmt0_13, %m29, %ormt0_13 : f32
        %gtmt0_14 = arith.cmpf ogt, %m30, %m14 : f32
        %unmt0_14 = arith.cmpf uno, %m30, %m30 : f32
        %ormt0_14 = arith.select %gtmt0_14, %m30, %m14 : f32
        %mt0_14 = arith.select %unmt0_14, %m30, %ormt0_14 : f32
        %gtmt0_15 = arith.cmpf ogt, %m31, %m15 : f32
        %unmt0_15 = arith.cmpf uno, %m31, %m31 : f32
        %ormt0_15 = arith.select %gtmt0_15, %m31, %m15 : f32
        %mt0_15 = arith.select %unmt0_15, %m31, %ormt0_15 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_8, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_8, %mt0_8 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_8, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_8, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_9, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_9, %mt0_9 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_9, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_9, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_10, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_10, %mt0_10 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_10, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_10, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_11, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_11, %mt0_11 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_11, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_11, %ormt1_3 : f32
        %gtmt1_4 = arith.cmpf ogt, %mt0_12, %mt0_4 : f32
        %unmt1_4 = arith.cmpf uno, %mt0_12, %mt0_12 : f32
        %ormt1_4 = arith.select %gtmt1_4, %mt0_12, %mt0_4 : f32
        %mt1_4 = arith.select %unmt1_4, %mt0_12, %ormt1_4 : f32
        %gtmt1_5 = arith.cmpf ogt, %mt0_13, %mt0_5 : f32
        %unmt1_5 = arith.cmpf uno, %mt0_13, %mt0_13 : f32
        %ormt1_5 = arith.select %gtmt1_5, %mt0_13, %mt0_5 : f32
        %mt1_5 = arith.select %unmt1_5, %mt0_13, %ormt1_5 : f32
        %gtmt1_6 = arith.cmpf ogt, %mt0_14, %mt0_6 : f32
        %unmt1_6 = arith.cmpf uno, %mt0_14, %mt0_14 : f32
        %ormt1_6 = arith.select %gtmt1_6, %mt0_14, %mt0_6 : f32
        %mt1_6 = arith.select %unmt1_6, %mt0_14, %ormt1_6 : f32
        %gtmt1_7 = arith.cmpf ogt, %mt0_15, %mt0_7 : f32
        %unmt1_7 = arith.cmpf uno, %mt0_15, %mt0_15 : f32
        %ormt1_7 = arith.select %gtmt1_7, %mt0_15, %mt0_7 : f32
        %mt1_7 = arith.select %unmt1_7, %mt0_15, %ormt1_7 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_4, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_4, %mt1_4 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_4, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_4, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_5, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_5, %mt1_5 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_5, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_5, %ormt2_1 : f32
        %gtmt2_2 = arith.cmpf ogt, %mt1_6, %mt1_2 : f32
        %unmt2_2 = arith.cmpf uno, %mt1_6, %mt1_6 : f32
        %ormt2_2 = arith.select %gtmt2_2, %mt1_6, %mt1_2 : f32
        %mt2_2 = arith.select %unmt2_2, %mt1_6, %ormt2_2 : f32
        %gtmt2_3 = arith.cmpf ogt, %mt1_7, %mt1_3 : f32
        %unmt2_3 = arith.cmpf uno, %mt1_7, %mt1_7 : f32
        %ormt2_3 = arith.select %gtmt2_3, %mt1_7, %mt1_3 : f32
        %mt2_3 = arith.select %unmt2_3, %mt1_7, %ormt2_3 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_2, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_2, %mt2_2 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_2, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_2, %ormt3_0 : f32
        %gtmt3_1 = arith.cmpf ogt, %mt2_3, %mt2_1 : f32
        %unmt3_1 = arith.cmpf uno, %mt2_3, %mt2_3 : f32
        %ormt3_1 = arith.select %gtmt3_1, %mt2_3, %mt2_1 : f32
        %mt3_1 = arith.select %unmt3_1, %mt2_3, %ormt3_1 : f32
        %gtmt4_0 = arith.cmpf ogt, %mt3_1, %mt3_0 : f32
        %unmt4_0 = arith.cmpf uno, %mt3_1, %mt3_1 : f32
        %ormt4_0 = arith.select %gtmt4_0, %mt3_1, %mt3_0 : f32
        %mt4_0 = arith.select %unmt4_0, %mt3_1, %ormt4_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15, %s16, %s17, %s18, %s19, %s20, %s21, %s22, %s23, %s24, %s25, %s26, %s27, %s28, %s29, %s30, %s31 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero, %b16 = %positive_zero, %b17 = %positive_zero, %b18 = %positive_zero, %b19 = %positive_zero, %b20 = %positive_zero, %b21 = %positive_zero, %b22 = %positive_zero, %b23 = %positive_zero, %b24 = %positive_zero, %b25 = %positive_zero, %b26 = %positive_zero, %b27 = %positive_zero, %b28 = %positive_zero, %b29 = %positive_zero, %b30 = %positive_zero, %b31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<8388608xf32>
          %dq0_0 = arith.subf %vq0_0, %mt4_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<8388608xf32>
          %dq1_0 = arith.subf %vq1_0, %mt4_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<8388608xf32>
          %dq2_0 = arith.subf %vq2_0, %mt4_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<8388608xf32>
          %dq3_0 = arith.subf %vq3_0, %mt4_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<8388608xf32>
          %dq4_0 = arith.subf %vq4_0, %mt4_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<8388608xf32>
          %dq5_0 = arith.subf %vq5_0, %mt4_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<8388608xf32>
          %dq6_0 = arith.subf %vq6_0, %mt4_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<8388608xf32>
          %dq7_0 = arith.subf %vq7_0, %mt4_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq8_0 = arith.addi %qstep_base, %col8 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<8388608xf32>
          %dq8_0 = arith.subf %vq8_0, %mt4_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq9_0 = arith.addi %qstep_base, %col9 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<8388608xf32>
          %dq9_0 = arith.subf %vq9_0, %mt4_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq10_0 = arith.addi %qstep_base, %col10 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<8388608xf32>
          %dq10_0 = arith.subf %vq10_0, %mt4_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq11_0 = arith.addi %qstep_base, %col11 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<8388608xf32>
          %dq11_0 = arith.subf %vq11_0, %mt4_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq12_0 = arith.addi %qstep_base, %col12 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<8388608xf32>
          %dq12_0 = arith.subf %vq12_0, %mt4_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq13_0 = arith.addi %qstep_base, %col13 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<8388608xf32>
          %dq13_0 = arith.subf %vq13_0, %mt4_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq14_0 = arith.addi %qstep_base, %col14 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<8388608xf32>
          %dq14_0 = arith.subf %vq14_0, %mt4_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq15_0 = arith.addi %qstep_base, %col15 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<8388608xf32>
          %dq15_0 = arith.subf %vq15_0, %mt4_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq16_0 = arith.addi %qstep_base, %col16 : index
          %vq16_0 = memref.load %x[%iq16_0] : memref<8388608xf32>
          %dq16_0 = arith.subf %vq16_0, %mt4_0 : f32
          %eq16_0 = math.exp %dq16_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_0 = arith.addf %b16, %eq16_0 : f32
          %iq17_0 = arith.addi %qstep_base, %col17 : index
          %vq17_0 = memref.load %x[%iq17_0] : memref<8388608xf32>
          %dq17_0 = arith.subf %vq17_0, %mt4_0 : f32
          %eq17_0 = math.exp %dq17_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_0 = arith.addf %b17, %eq17_0 : f32
          %iq18_0 = arith.addi %qstep_base, %col18 : index
          %vq18_0 = memref.load %x[%iq18_0] : memref<8388608xf32>
          %dq18_0 = arith.subf %vq18_0, %mt4_0 : f32
          %eq18_0 = math.exp %dq18_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_0 = arith.addf %b18, %eq18_0 : f32
          %iq19_0 = arith.addi %qstep_base, %col19 : index
          %vq19_0 = memref.load %x[%iq19_0] : memref<8388608xf32>
          %dq19_0 = arith.subf %vq19_0, %mt4_0 : f32
          %eq19_0 = math.exp %dq19_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_0 = arith.addf %b19, %eq19_0 : f32
          %iq20_0 = arith.addi %qstep_base, %col20 : index
          %vq20_0 = memref.load %x[%iq20_0] : memref<8388608xf32>
          %dq20_0 = arith.subf %vq20_0, %mt4_0 : f32
          %eq20_0 = math.exp %dq20_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_0 = arith.addf %b20, %eq20_0 : f32
          %iq21_0 = arith.addi %qstep_base, %col21 : index
          %vq21_0 = memref.load %x[%iq21_0] : memref<8388608xf32>
          %dq21_0 = arith.subf %vq21_0, %mt4_0 : f32
          %eq21_0 = math.exp %dq21_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_0 = arith.addf %b21, %eq21_0 : f32
          %iq22_0 = arith.addi %qstep_base, %col22 : index
          %vq22_0 = memref.load %x[%iq22_0] : memref<8388608xf32>
          %dq22_0 = arith.subf %vq22_0, %mt4_0 : f32
          %eq22_0 = math.exp %dq22_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_0 = arith.addf %b22, %eq22_0 : f32
          %iq23_0 = arith.addi %qstep_base, %col23 : index
          %vq23_0 = memref.load %x[%iq23_0] : memref<8388608xf32>
          %dq23_0 = arith.subf %vq23_0, %mt4_0 : f32
          %eq23_0 = math.exp %dq23_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_0 = arith.addf %b23, %eq23_0 : f32
          %iq24_0 = arith.addi %qstep_base, %col24 : index
          %vq24_0 = memref.load %x[%iq24_0] : memref<8388608xf32>
          %dq24_0 = arith.subf %vq24_0, %mt4_0 : f32
          %eq24_0 = math.exp %dq24_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_0 = arith.addf %b24, %eq24_0 : f32
          %iq25_0 = arith.addi %qstep_base, %col25 : index
          %vq25_0 = memref.load %x[%iq25_0] : memref<8388608xf32>
          %dq25_0 = arith.subf %vq25_0, %mt4_0 : f32
          %eq25_0 = math.exp %dq25_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_0 = arith.addf %b25, %eq25_0 : f32
          %iq26_0 = arith.addi %qstep_base, %col26 : index
          %vq26_0 = memref.load %x[%iq26_0] : memref<8388608xf32>
          %dq26_0 = arith.subf %vq26_0, %mt4_0 : f32
          %eq26_0 = math.exp %dq26_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_0 = arith.addf %b26, %eq26_0 : f32
          %iq27_0 = arith.addi %qstep_base, %col27 : index
          %vq27_0 = memref.load %x[%iq27_0] : memref<8388608xf32>
          %dq27_0 = arith.subf %vq27_0, %mt4_0 : f32
          %eq27_0 = math.exp %dq27_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_0 = arith.addf %b27, %eq27_0 : f32
          %iq28_0 = arith.addi %qstep_base, %col28 : index
          %vq28_0 = memref.load %x[%iq28_0] : memref<8388608xf32>
          %dq28_0 = arith.subf %vq28_0, %mt4_0 : f32
          %eq28_0 = math.exp %dq28_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_0 = arith.addf %b28, %eq28_0 : f32
          %iq29_0 = arith.addi %qstep_base, %col29 : index
          %vq29_0 = memref.load %x[%iq29_0] : memref<8388608xf32>
          %dq29_0 = arith.subf %vq29_0, %mt4_0 : f32
          %eq29_0 = math.exp %dq29_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_0 = arith.addf %b29, %eq29_0 : f32
          %iq30_0 = arith.addi %qstep_base, %col30 : index
          %vq30_0 = memref.load %x[%iq30_0] : memref<8388608xf32>
          %dq30_0 = arith.subf %vq30_0, %mt4_0 : f32
          %eq30_0 = math.exp %dq30_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_0 = arith.addf %b30, %eq30_0 : f32
          %iq31_0 = arith.addi %qstep_base, %col31 : index
          %vq31_0 = memref.load %x[%iq31_0] : memref<8388608xf32>
          %dq31_0 = arith.subf %vq31_0, %mt4_0 : f32
          %eq31_0 = math.exp %dq31_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_0 = arith.addf %b31, %eq31_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0, %nq8_0, %nq9_0, %nq10_0, %nq11_0, %nq12_0, %nq13_0, %nq14_0, %nq15_0, %nq16_0, %nq17_0, %nq18_0, %nq19_0, %nq20_0, %nq21_0, %nq22_0, %nq23_0, %nq24_0, %nq25_0, %nq26_0, %nq27_0, %nq28_0, %nq29_0, %nq30_0, %nq31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s16 : f32
        %st0_1 = arith.addf %s1, %s17 : f32
        %st0_2 = arith.addf %s2, %s18 : f32
        %st0_3 = arith.addf %s3, %s19 : f32
        %st0_4 = arith.addf %s4, %s20 : f32
        %st0_5 = arith.addf %s5, %s21 : f32
        %st0_6 = arith.addf %s6, %s22 : f32
        %st0_7 = arith.addf %s7, %s23 : f32
        %st0_8 = arith.addf %s8, %s24 : f32
        %st0_9 = arith.addf %s9, %s25 : f32
        %st0_10 = arith.addf %s10, %s26 : f32
        %st0_11 = arith.addf %s11, %s27 : f32
        %st0_12 = arith.addf %s12, %s28 : f32
        %st0_13 = arith.addf %s13, %s29 : f32
        %st0_14 = arith.addf %s14, %s30 : f32
        %st0_15 = arith.addf %s15, %s31 : f32
        %st1_0 = arith.addf %st0_0, %st0_8 : f32
        %st1_1 = arith.addf %st0_1, %st0_9 : f32
        %st1_2 = arith.addf %st0_2, %st0_10 : f32
        %st1_3 = arith.addf %st0_3, %st0_11 : f32
        %st1_4 = arith.addf %st0_4, %st0_12 : f32
        %st1_5 = arith.addf %st0_5, %st0_13 : f32
        %st1_6 = arith.addf %st0_6, %st0_14 : f32
        %st1_7 = arith.addf %st0_7, %st0_15 : f32
        %st2_0 = arith.addf %st1_0, %st1_4 : f32
        %st2_1 = arith.addf %st1_1, %st1_5 : f32
        %st2_2 = arith.addf %st1_2, %st1_6 : f32
        %st2_3 = arith.addf %st1_3, %st1_7 : f32
        %st3_0 = arith.addf %st2_0, %st2_2 : f32
        %st3_1 = arith.addf %st2_1, %st2_3 : f32
        %st4_0 = arith.addf %st3_0, %st3_1 : f32
        %inverse = arith.divf %unit, %st4_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<8388608xf32>
        %difference = arith.subf %xv, %mt4_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<8388608xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tconv_weight_2(%weight: memref<32768xf32>, %output: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c128 : index
      %r = arith.divui %i, %c128 : index
      %im = arith.muli %ic, %c256 : index
      %src = arith.addi %im, %r : index
      %v = memref.load %weight[%src] : memref<32768xf32>
      memref.store %v, %output[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched_2(%a: memref<32768xf32>, %b: memref<8388608xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 8192 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 1048576 : index
    %sa = arith.constant 0 : index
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
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<32768xf32>
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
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
        memref.store %dot, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tconv_gather_2(%ws: memref<16777216xf32>, %bias: memref<64xf32>, %output: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c256 = arith.constant 256 : index
    %c8192 = arith.constant 8192 : index
    scf.for %i = %zero to %count step %one {
      %ox = arith.remui %i, %c512 : index
      %r0 = arith.divui %i, %c512 : index
      %oy = arith.remui %r0, %c64 : index
      %r1 = arith.divui %r0, %c64 : index
      %oc = arith.remui %r1, %c64 : index
      %n = arith.divui %r1, %c64 : index
      %y = arith.divui %oy, %c2 : index
      %a = arith.remui %oy, %c2 : index
      %x = arith.divui %ox, %c2 : index
      %b = arith.remui %ox, %c2 : index
      %t0 = arith.muli %oc, %c2 : index
      %t1 = arith.addi %t0, %a : index
      %t2 = arith.muli %t1, %c2 : index
      %t3 = arith.addi %t2, %b : index
      %nb = arith.muli %n, %c256 : index
      %row = arith.addi %nb, %t3 : index
      %rp = arith.muli %row, %c8192 : index
      %yw = arith.muli %y, %c256 : index
      %s0 = arith.addi %rp, %yw : index
      %src = arith.addi %s0, %x : index
      %v = memref.load %ws[%src] : memref<16777216xf32>
      %bv = memref.load %bias[%oc] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_2(%in_0: memref<16777216xf32>, %in_1: memref<16777216xf32>, %output: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4194304 = arith.constant 4194304 : index
    %c32768 = arith.constant 32768 : index
    %c128 = arith.constant 128 : index
    %c64 = arith.constant 64 : index
    %c2097152 = arith.constant 2097152 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c4194304 : index
      %cr = arith.divui %i, %c32768 : index
      %c = arith.remui %cr, %c128 : index
      %r = arith.remui %i, %c32768 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c64 : index
      %cb0 = arith.muli %lc0, %c32768 : index
      %qb0 = arith.muli %q, %c2097152 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16777216xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c64 : index
      %cb1 = arith.muli %lc1, %c32768 : index
      %qb1 = arith.muli %q, %c2097152 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16777216xf32>
      %lt0 = arith.cmpi ult, %c, %c64 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_5(%input: memref<33554432xf32>, %weight: memref<73728xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 32768 : index
    %batch_stride = arith.constant 4194304 : index
    %out_length = arith.constant 32768 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 512 : index
    %stride_h = arith.constant 512 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 64 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 512 : index
    %extent_w = arith.constant 512 : index
    %shift_w = arith.constant 511 : index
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
          %x = memref.load %input[%address] : memref<33554432xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col(%input: memref<16777216xf32>, %output: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %c64 = arith.constant 64 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c2097152 = arith.constant 2097152 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c64 : index
      %bp = arith.divui %i, %c64 : index
      %b = arith.divui %bp, %c32768 : index
      %p = arith.remui %bp, %c32768 : index
      %oh = arith.divui %p, %c512 : index
      %ow = arith.remui %p, %c512 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c2097152 : index
      %chan = arith.muli %icl, %c32768 : index
      %rowo = arith.muli %pc_h, %c512 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<16777216xf32>
      memref.store %xl, %output[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_4(%a: memref<16777216xf32>, %b: memref<256xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 4 : index
    %pb = arith.constant 64 : index
    %rb = arith.constant 262144 : index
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
          %av = memref.load %a[%a_index] : memref<16777216xf32>
          %bv = memref.load %b[%b_index] : memref<256xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<1048576xf32>, %out: memref<1048576xf32>, %bias: memref<4xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %c4 = arith.constant 4 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c32768 : index
      %r = arith.divui %i, %c32768 : index
      %channel = arith.remui %r, %c4 : index
      %b = arith.divui %r, %c4 : index
      %bp0 = arith.muli %b, %c32768 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c4 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<1048576xf32>
      %bv = memref.load %bias[%channel] : memref<4xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %out[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }
}
