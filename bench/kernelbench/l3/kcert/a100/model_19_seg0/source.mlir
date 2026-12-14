module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s164: memref<1505280xf32>, %s0: memref<864xf32>, %s85: memref<1xi64>, %s83: memref<32xf32>, %s84: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s3: memref<288xf32>, %s88: memref<1xi64>, %s86: memref<32xf32>, %s87: memref<32xf32>, %s4: memref<32xf32>, %s5: memref<32xf32>, %s6: memref<2048xf32>, %s91: memref<1xi64>, %s89: memref<64xf32>, %s90: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %s9: memref<576xf32>, %s94: memref<1xi64>, %s92: memref<64xf32>, %s93: memref<64xf32>, %s10: memref<64xf32>, %s11: memref<64xf32>, %s12: memref<8192xf32>, %s97: memref<1xi64>, %s95: memref<128xf32>, %s96: memref<128xf32>, %s13: memref<128xf32>, %s14: memref<128xf32>, %s15: memref<1152xf32>, %s100: memref<1xi64>, %s98: memref<128xf32>, %s99: memref<128xf32>, %s16: memref<128xf32>, %s17: memref<128xf32>, %s18: memref<16384xf32>, %s103: memref<1xi64>, %s101: memref<128xf32>, %s102: memref<128xf32>, %s19: memref<128xf32>, %s20: memref<128xf32>, %s21: memref<1152xf32>, %s106: memref<1xi64>, %s104: memref<128xf32>, %s105: memref<128xf32>, %s22: memref<128xf32>, %s23: memref<128xf32>, %s24: memref<32768xf32>, %s109: memref<1xi64>, %s107: memref<256xf32>, %s108: memref<256xf32>, %s25: memref<256xf32>, %s26: memref<256xf32>, %s27: memref<2304xf32>, %s112: memref<1xi64>, %s110: memref<256xf32>, %s111: memref<256xf32>, %s28: memref<256xf32>, %s29: memref<256xf32>, %s30: memref<65536xf32>, %s115: memref<1xi64>, %s113: memref<256xf32>, %s114: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %s33: memref<2304xf32>, %s118: memref<1xi64>, %s116: memref<256xf32>, %s117: memref<256xf32>, %s34: memref<256xf32>, %s35: memref<256xf32>, %s36: memref<131072xf32>, %s121: memref<1xi64>, %s119: memref<512xf32>, %s120: memref<512xf32>, %s37: memref<512xf32>, %s38: memref<512xf32>, %s39: memref<4608xf32>, %s124: memref<1xi64>, %s122: memref<512xf32>, %s123: memref<512xf32>, %s40: memref<512xf32>, %s41: memref<512xf32>, %s42: memref<262144xf32>, %s127: memref<1xi64>, %s125: memref<512xf32>, %s126: memref<512xf32>, %s43: memref<512xf32>, %s44: memref<512xf32>, %s45: memref<4608xf32>, %s130: memref<1xi64>, %s128: memref<512xf32>, %s129: memref<512xf32>, %s46: memref<512xf32>, %s47: memref<512xf32>, %s48: memref<262144xf32>, %s133: memref<1xi64>, %s131: memref<512xf32>, %s132: memref<512xf32>, %s49: memref<512xf32>, %s50: memref<512xf32>, %s51: memref<4608xf32>, %s136: memref<1xi64>, %s134: memref<512xf32>, %s135: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s54: memref<262144xf32>, %s139: memref<1xi64>, %s137: memref<512xf32>, %s138: memref<512xf32>, %s55: memref<512xf32>, %s56: memref<512xf32>, %s57: memref<4608xf32>, %s142: memref<1xi64>, %s140: memref<512xf32>, %s141: memref<512xf32>, %s58: memref<512xf32>, %s59: memref<512xf32>, %s60: memref<262144xf32>, %s145: memref<1xi64>, %s143: memref<512xf32>, %s144: memref<512xf32>, %s61: memref<512xf32>, %s62: memref<512xf32>, %s63: memref<4608xf32>, %s148: memref<1xi64>, %s146: memref<512xf32>, %s147: memref<512xf32>, %s64: memref<512xf32>, %s65: memref<512xf32>, %s66: memref<262144xf32>, %s151: memref<1xi64>, %s149: memref<512xf32>, %s150: memref<512xf32>, %s67: memref<512xf32>, %s68: memref<512xf32>, %s69: memref<4608xf32>, %s154: memref<1xi64>, %s152: memref<512xf32>, %s153: memref<512xf32>, %s70: memref<512xf32>, %s71: memref<512xf32>, %s72: memref<524288xf32>, %s157: memref<1xi64>, %s155: memref<1024xf32>, %s156: memref<1024xf32>, %s73: memref<1024xf32>, %s74: memref<1024xf32>, %s75: memref<9216xf32>, %s160: memref<1xi64>, %s158: memref<1024xf32>, %s159: memref<1024xf32>, %s76: memref<1024xf32>, %s77: memref<1024xf32>, %s78: memref<1048576xf32>, %s163: memref<1xi64>, %s161: memref<1024xf32>, %s162: memref<1024xf32>, %s79: memref<1024xf32>, %s80: memref<1024xf32>, %s81: memref<1024000xf32>, %s301: memref<10000xf32>, %s82: memref<1000xf32>) {
    %c3386880 = arith.constant 3386880 : index
    %c125440 = arith.constant 125440 : index
    %c32 = arith.constant 32 : index
    %c27 = arith.constant 27 : index
    %c4014080 = arith.constant 4014080 : index
    %c1 = arith.constant 1 : index
    %c320 = arith.constant 320 : index
    %c640 = arith.constant 640 : index
    %c64 = arith.constant 64 : index
    %c8028160 = arith.constant 8028160 : index
    %c2007040 = arith.constant 2007040 : index
    %c1280 = arith.constant 1280 : index
    %c128 = arith.constant 128 : index
    %c1003520 = arith.constant 1003520 : index
    %c2560 = arith.constant 2560 : index
    %c256 = arith.constant 256 : index
    %c501760 = arith.constant 501760 : index
    %c5120 = arith.constant 5120 : index
    %c512 = arith.constant 512 : index
    %c250880 = arith.constant 250880 : index
    %c262144 = arith.constant 262144 : index
    %c1024 = arith.constant 1024 : index
    %c10240 = arith.constant 10240 : index
    %c524288 = arith.constant 524288 : index
    %c2048 = arith.constant 2048 : index
    %c10 = arith.constant 10 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_col_3386880_s0 = memref.alloc() : memref<3386880xf32>
    %ws_conv_part_4014080_s0 = memref.alloc() : memref<4014080xf32>
    %s165 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s168 = memref.alloc() : memref<32xf32>
    %s169 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s2 = memref.alloc() : memref<32xf32>
    %s167 = memref.alloc() : memref<4014080xf32>
    %s170 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s7 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s7 = memref.alloc() : memref<16384xf32>
    %s173 = memref.alloc() : memref<32xf32>
    %s174 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s7 = memref.alloc() : memref<32xf32>
    %s172 = memref.alloc() : memref<4014080xf32>
    %s175 = memref.alloc() : memref<8028160xf32>
    %ws_bn_16384_a_s12 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s12 = memref.alloc() : memref<16384xf32>
    %s178 = memref.alloc() : memref<64xf32>
    %s179 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s12 = memref.alloc() : memref<64xf32>
    %s177 = memref.alloc() : memref<8028160xf32>
    %s180 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s17 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s17 = memref.alloc() : memref<14336xf32>
    %s183 = memref.alloc() : memref<64xf32>
    %s184 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s17 = memref.alloc() : memref<64xf32>
    %s182 = memref.alloc() : memref<2007040xf32>
    %s185 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s22 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s22 = memref.alloc() : memref<28672xf32>
    %s188 = memref.alloc() : memref<128xf32>
    %s189 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s22 = memref.alloc() : memref<128xf32>
    %s187 = memref.alloc() : memref<4014080xf32>
    %s190 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s27 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s27 = memref.alloc() : memref<28672xf32>
    %s193 = memref.alloc() : memref<128xf32>
    %s194 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s27 = memref.alloc() : memref<128xf32>
    %s192 = memref.alloc() : memref<4014080xf32>
    %s195 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s32 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s32 = memref.alloc() : memref<28672xf32>
    %s198 = memref.alloc() : memref<128xf32>
    %s199 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s32 = memref.alloc() : memref<128xf32>
    %s197 = memref.alloc() : memref<4014080xf32>
    %s200 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s37 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s37 = memref.alloc() : memref<20480xf32>
    %s203 = memref.alloc() : memref<128xf32>
    %s204 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s37 = memref.alloc() : memref<128xf32>
    %s202 = memref.alloc() : memref<1003520xf32>
    %s205 = memref.alloc() : memref<2007040xf32>
    %ws_bn_40960_a_s42 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s42 = memref.alloc() : memref<40960xf32>
    %s208 = memref.alloc() : memref<256xf32>
    %s209 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s42 = memref.alloc() : memref<256xf32>
    %s207 = memref.alloc() : memref<2007040xf32>
    %s210 = memref.alloc() : memref<2007040xf32>
    %ws_bn_40960_a_s47 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s47 = memref.alloc() : memref<40960xf32>
    %s213 = memref.alloc() : memref<256xf32>
    %s214 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s47 = memref.alloc() : memref<256xf32>
    %s212 = memref.alloc() : memref<2007040xf32>
    %s215 = memref.alloc() : memref<2007040xf32>
    %ws_bn_40960_a_s52 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s52 = memref.alloc() : memref<40960xf32>
    %s218 = memref.alloc() : memref<256xf32>
    %s219 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s52 = memref.alloc() : memref<256xf32>
    %s217 = memref.alloc() : memref<2007040xf32>
    %s220 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s57 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s57 = memref.alloc() : memref<14336xf32>
    %s223 = memref.alloc() : memref<256xf32>
    %s224 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s57 = memref.alloc() : memref<256xf32>
    %s222 = memref.alloc() : memref<501760xf32>
    %s225 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s62 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s62 = memref.alloc() : memref<28672xf32>
    %s228 = memref.alloc() : memref<512xf32>
    %s229 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s62 = memref.alloc() : memref<512xf32>
    %s227 = memref.alloc() : memref<1003520xf32>
    %s230 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s67 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s67 = memref.alloc() : memref<28672xf32>
    %s233 = memref.alloc() : memref<512xf32>
    %s234 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s67 = memref.alloc() : memref<512xf32>
    %s232 = memref.alloc() : memref<1003520xf32>
    %s235 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s72 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s72 = memref.alloc() : memref<28672xf32>
    %s238 = memref.alloc() : memref<512xf32>
    %s239 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s72 = memref.alloc() : memref<512xf32>
    %s237 = memref.alloc() : memref<1003520xf32>
    %s240 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s77 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s77 = memref.alloc() : memref<28672xf32>
    %s243 = memref.alloc() : memref<512xf32>
    %s244 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s77 = memref.alloc() : memref<512xf32>
    %s242 = memref.alloc() : memref<1003520xf32>
    %s245 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s82 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s82 = memref.alloc() : memref<28672xf32>
    %s248 = memref.alloc() : memref<512xf32>
    %s249 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s82 = memref.alloc() : memref<512xf32>
    %s247 = memref.alloc() : memref<1003520xf32>
    %s250 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s87 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s87 = memref.alloc() : memref<28672xf32>
    %s253 = memref.alloc() : memref<512xf32>
    %s254 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s87 = memref.alloc() : memref<512xf32>
    %s252 = memref.alloc() : memref<1003520xf32>
    %s255 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s92 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s92 = memref.alloc() : memref<28672xf32>
    %s258 = memref.alloc() : memref<512xf32>
    %s259 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s92 = memref.alloc() : memref<512xf32>
    %s257 = memref.alloc() : memref<1003520xf32>
    %s260 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s97 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s97 = memref.alloc() : memref<28672xf32>
    %s263 = memref.alloc() : memref<512xf32>
    %s264 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s97 = memref.alloc() : memref<512xf32>
    %s262 = memref.alloc() : memref<1003520xf32>
    %s265 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s102 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s102 = memref.alloc() : memref<28672xf32>
    %s268 = memref.alloc() : memref<512xf32>
    %s269 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s102 = memref.alloc() : memref<512xf32>
    %s267 = memref.alloc() : memref<1003520xf32>
    %s270 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s107 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s107 = memref.alloc() : memref<28672xf32>
    %s273 = memref.alloc() : memref<512xf32>
    %s274 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s107 = memref.alloc() : memref<512xf32>
    %s272 = memref.alloc() : memref<1003520xf32>
    %s275 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s112 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s112 = memref.alloc() : memref<28672xf32>
    %s278 = memref.alloc() : memref<512xf32>
    %s279 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s112 = memref.alloc() : memref<512xf32>
    %s277 = memref.alloc() : memref<1003520xf32>
    %s280 = memref.alloc() : memref<250880xf32>
    %s283 = memref.alloc() : memref<512xf32>
    %s284 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s117 = memref.alloc() : memref<512xf32>
    %s282 = memref.alloc() : memref<250880xf32>
    %ws_conv_col_262144_s120 = memref.alloc() : memref<262144xf32>
    %ws_conv_part_1048576_s120 = memref.alloc() : memref<1048576xf32>
    %s285 = memref.alloc() : memref<501760xf32>
    %s288 = memref.alloc() : memref<1024xf32>
    %s289 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s122 = memref.alloc() : memref<1024xf32>
    %s287 = memref.alloc() : memref<501760xf32>
    %s290 = memref.alloc() : memref<501760xf32>
    %s293 = memref.alloc() : memref<1024xf32>
    %s294 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s127 = memref.alloc() : memref<1024xf32>
    %s292 = memref.alloc() : memref<501760xf32>
    %ws_conv_col_524288_s130 = memref.alloc() : memref<524288xf32>
    %ws_conv_part_2097152_s130 = memref.alloc() : memref<2097152xf32>
    %s295 = memref.alloc() : memref<501760xf32>
    %s298 = memref.alloc() : memref<1024xf32>
    %s299 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s132 = memref.alloc() : memref<1024xf32>
    %s297 = memref.alloc() : memref<501760xf32>
    %s300 = memref.alloc() : memref<10240xf32>
    func.call @conv_im2col(%s164, %ws_conv_col_3386880_s0, %c3386880) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<1505280xf32>, memref<3386880xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_3386880_s0, %s0, %ws_conv_part_4014080_s0, %c125440, %c32, %c27) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<3386880xf32>, memref<864xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_4014080_s0, %s165, %c4014080) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s85, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s165, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s165, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s168, %s169, %ws_bn_32_var_s2, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s83, %s84, %s168, %ws_bn_32_var_s2, %c32) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s165, %s168, %s169, %s1, %s2, %s167, %c4014080) {kcert.stage = "s3_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds(%s167, %s3, %s170, %c320) {kcert.stage = "s5_archived_conv_folds"} : (memref<4014080xf32>, memref<288xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s88, %c1) {kcert.stage = "s6_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s170, %ws_bn_16384_a_s7, %ws_bn_16384_b_s7, %c32) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s170, %ws_bn_16384_a_s7, %ws_bn_16384_b_s7, %s173, %s174, %ws_bn_32_var_s7, %c32) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s86, %s87, %s173, %ws_bn_32_var_s7, %c32) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s170, %s173, %s174, %s4, %s5, %s172, %c4014080) {kcert.stage = "s8_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv2d(%s172, %s6, %s175, %c640) {kcert.stage = "s10_archived_conv_direct"} : (memref<4014080xf32>, memref<2048xf32>, memref<8028160xf32>, index) -> ()
    func.call @tensor_op(%s91, %c1) {kcert.stage = "s11_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_0(%s175, %ws_bn_16384_a_s12, %ws_bn_16384_b_s12, %c64) {kcert.stage = "s12_archived_bn_stats_0"} : (memref<8028160xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s175, %ws_bn_16384_a_s12, %ws_bn_16384_b_s12, %s178, %s179, %ws_bn_64_var_s12, %c64) {kcert.stage = "s12_archived_bn_stats_1"} : (memref<8028160xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s89, %s90, %s178, %ws_bn_64_var_s12, %c64) {kcert.stage = "s12_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s175, %s178, %s179, %s7, %s8, %s177, %c8028160) {kcert.stage = "s13_archived_bn_apply"} : (memref<8028160xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_folds_0(%s177, %s9, %s180, %c640) {kcert.stage = "s15_archived_conv_folds"} : (memref<8028160xf32>, memref<576xf32>, memref<2007040xf32>, index) -> ()
    func.call @tensor_op(%s94, %c1) {kcert.stage = "s16_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_1(%s180, %ws_bn_14336_a_s17, %ws_bn_14336_b_s17, %c64) {kcert.stage = "s17_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s180, %ws_bn_14336_a_s17, %ws_bn_14336_b_s17, %s183, %s184, %ws_bn_64_var_s17, %c64) {kcert.stage = "s17_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_1(%s92, %s93, %s183, %ws_bn_64_var_s17, %c64) {kcert.stage = "s17_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s180, %s183, %s184, %s10, %s11, %s182, %c2007040) {kcert.stage = "s18_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_0(%s182, %s12, %s185, %c1280) {kcert.stage = "s20_archived_conv_direct"} : (memref<2007040xf32>, memref<8192xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s97, %c1) {kcert.stage = "s21_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_2(%s185, %ws_bn_28672_a_s22, %ws_bn_28672_b_s22, %c128) {kcert.stage = "s22_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s185, %ws_bn_28672_a_s22, %ws_bn_28672_b_s22, %s188, %s189, %ws_bn_128_var_s22, %c128) {kcert.stage = "s22_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_2(%s95, %s96, %s188, %ws_bn_128_var_s22, %c128) {kcert.stage = "s22_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s185, %s188, %s189, %s13, %s14, %s187, %c4014080) {kcert.stage = "s23_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds_1(%s187, %s15, %s190, %c1280) {kcert.stage = "s25_archived_conv_folds"} : (memref<4014080xf32>, memref<1152xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s100, %c1) {kcert.stage = "s26_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_2(%s190, %ws_bn_28672_a_s27, %ws_bn_28672_b_s27, %c128) {kcert.stage = "s27_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s190, %ws_bn_28672_a_s27, %ws_bn_28672_b_s27, %s193, %s194, %ws_bn_128_var_s27, %c128) {kcert.stage = "s27_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_2(%s98, %s99, %s193, %ws_bn_128_var_s27, %c128) {kcert.stage = "s27_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s190, %s193, %s194, %s16, %s17, %s192, %c4014080) {kcert.stage = "s28_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv2d_1(%s192, %s18, %s195, %c1280) {kcert.stage = "s30_archived_conv_direct"} : (memref<4014080xf32>, memref<16384xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s103, %c1) {kcert.stage = "s31_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_2(%s195, %ws_bn_28672_a_s32, %ws_bn_28672_b_s32, %c128) {kcert.stage = "s32_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s195, %ws_bn_28672_a_s32, %ws_bn_28672_b_s32, %s198, %s199, %ws_bn_128_var_s32, %c128) {kcert.stage = "s32_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_2(%s101, %s102, %s198, %ws_bn_128_var_s32, %c128) {kcert.stage = "s32_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s195, %s198, %s199, %s19, %s20, %s197, %c4014080) {kcert.stage = "s33_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds_2(%s197, %s21, %s200, %c1280) {kcert.stage = "s35_archived_conv_folds"} : (memref<4014080xf32>, memref<1152xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s106, %c1) {kcert.stage = "s36_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_3(%s200, %ws_bn_20480_a_s37, %ws_bn_20480_b_s37, %c128) {kcert.stage = "s37_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s200, %ws_bn_20480_a_s37, %ws_bn_20480_b_s37, %s203, %s204, %ws_bn_128_var_s37, %c128) {kcert.stage = "s37_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_3(%s104, %s105, %s203, %ws_bn_128_var_s37, %c128) {kcert.stage = "s37_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_3(%s200, %s203, %s204, %s22, %s23, %s202, %c1003520) {kcert.stage = "s38_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_2(%s202, %s24, %s205, %c2560) {kcert.stage = "s40_archived_conv_direct"} : (memref<1003520xf32>, memref<32768xf32>, memref<2007040xf32>, index) -> ()
    func.call @tensor_op(%s109, %c1) {kcert.stage = "s41_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_4(%s205, %ws_bn_40960_a_s42, %ws_bn_40960_b_s42, %c256) {kcert.stage = "s42_archived_bn_stats_0"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s205, %ws_bn_40960_a_s42, %ws_bn_40960_b_s42, %s208, %s209, %ws_bn_256_var_s42, %c256) {kcert.stage = "s42_archived_bn_stats_1"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_4(%s107, %s108, %s208, %ws_bn_256_var_s42, %c256) {kcert.stage = "s42_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s205, %s208, %s209, %s25, %s26, %s207, %c2007040) {kcert.stage = "s43_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_folds_3(%s207, %s27, %s210, %c2560) {kcert.stage = "s45_archived_conv_folds"} : (memref<2007040xf32>, memref<2304xf32>, memref<2007040xf32>, index) -> ()
    func.call @tensor_op(%s112, %c1) {kcert.stage = "s46_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_4(%s210, %ws_bn_40960_a_s47, %ws_bn_40960_b_s47, %c256) {kcert.stage = "s47_archived_bn_stats_0"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s210, %ws_bn_40960_a_s47, %ws_bn_40960_b_s47, %s213, %s214, %ws_bn_256_var_s47, %c256) {kcert.stage = "s47_archived_bn_stats_1"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_4(%s110, %s111, %s213, %ws_bn_256_var_s47, %c256) {kcert.stage = "s47_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s210, %s213, %s214, %s28, %s29, %s212, %c2007040) {kcert.stage = "s48_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_3(%s212, %s30, %s215, %c2560) {kcert.stage = "s50_archived_conv_direct"} : (memref<2007040xf32>, memref<65536xf32>, memref<2007040xf32>, index) -> ()
    func.call @tensor_op(%s115, %c1) {kcert.stage = "s51_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_5(%s215, %ws_bn_40960_a_s52, %ws_bn_40960_b_s52, %c256) {kcert.stage = "s52_archived_bn_stats_0"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s215, %ws_bn_40960_a_s52, %ws_bn_40960_b_s52, %s218, %s219, %ws_bn_256_var_s52, %c256) {kcert.stage = "s52_archived_bn_stats_1"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_4(%s113, %s114, %s218, %ws_bn_256_var_s52, %c256) {kcert.stage = "s52_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s215, %s218, %s219, %s31, %s32, %s217, %c2007040) {kcert.stage = "s53_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_folds_4(%s217, %s33, %s220, %c2560) {kcert.stage = "s55_archived_conv_folds"} : (memref<2007040xf32>, memref<2304xf32>, memref<501760xf32>, index) -> ()
    func.call @tensor_op(%s118, %c1) {kcert.stage = "s56_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_6(%s220, %ws_bn_14336_a_s57, %ws_bn_14336_b_s57, %c256) {kcert.stage = "s57_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s220, %ws_bn_14336_a_s57, %ws_bn_14336_b_s57, %s223, %s224, %ws_bn_256_var_s57, %c256) {kcert.stage = "s57_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_5(%s116, %s117, %s223, %ws_bn_256_var_s57, %c256) {kcert.stage = "s57_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_5(%s220, %s223, %s224, %s34, %s35, %s222, %c501760) {kcert.stage = "s58_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv2d_4(%s222, %s36, %s225, %c5120) {kcert.stage = "s60_archived_conv_direct"} : (memref<501760xf32>, memref<131072xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s121, %c1) {kcert.stage = "s61_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_7(%s225, %ws_bn_28672_a_s62, %ws_bn_28672_b_s62, %c512) {kcert.stage = "s62_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s225, %ws_bn_28672_a_s62, %ws_bn_28672_b_s62, %s228, %s229, %ws_bn_512_var_s62, %c512) {kcert.stage = "s62_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s119, %s120, %s228, %ws_bn_512_var_s62, %c512) {kcert.stage = "s62_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s225, %s228, %s229, %s37, %s38, %s227, %c1003520) {kcert.stage = "s63_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s227, %s39, %s230, %c5120) {kcert.stage = "s65_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s124, %c1) {kcert.stage = "s66_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_7(%s230, %ws_bn_28672_a_s67, %ws_bn_28672_b_s67, %c512) {kcert.stage = "s67_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s230, %ws_bn_28672_a_s67, %ws_bn_28672_b_s67, %s233, %s234, %ws_bn_512_var_s67, %c512) {kcert.stage = "s67_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s122, %s123, %s233, %ws_bn_512_var_s67, %c512) {kcert.stage = "s67_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s230, %s233, %s234, %s40, %s41, %s232, %c1003520) {kcert.stage = "s68_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_5(%s232, %s42, %s235, %c5120) {kcert.stage = "s70_archived_conv_direct"} : (memref<1003520xf32>, memref<262144xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s127, %c1) {kcert.stage = "s71_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_7(%s235, %ws_bn_28672_a_s72, %ws_bn_28672_b_s72, %c512) {kcert.stage = "s72_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s235, %ws_bn_28672_a_s72, %ws_bn_28672_b_s72, %s238, %s239, %ws_bn_512_var_s72, %c512) {kcert.stage = "s72_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s125, %s126, %s238, %ws_bn_512_var_s72, %c512) {kcert.stage = "s72_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s235, %s238, %s239, %s43, %s44, %s237, %c1003520) {kcert.stage = "s73_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s237, %s45, %s240, %c5120) {kcert.stage = "s75_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s130, %c1) {kcert.stage = "s76_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_7(%s240, %ws_bn_28672_a_s77, %ws_bn_28672_b_s77, %c512) {kcert.stage = "s77_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s240, %ws_bn_28672_a_s77, %ws_bn_28672_b_s77, %s243, %s244, %ws_bn_512_var_s77, %c512) {kcert.stage = "s77_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s128, %s129, %s243, %ws_bn_512_var_s77, %c512) {kcert.stage = "s77_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s240, %s243, %s244, %s46, %s47, %s242, %c1003520) {kcert.stage = "s78_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_5(%s242, %s48, %s245, %c5120) {kcert.stage = "s80_archived_conv_direct"} : (memref<1003520xf32>, memref<262144xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s133, %c1) {kcert.stage = "s81_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_7(%s245, %ws_bn_28672_a_s82, %ws_bn_28672_b_s82, %c512) {kcert.stage = "s82_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s245, %ws_bn_28672_a_s82, %ws_bn_28672_b_s82, %s248, %s249, %ws_bn_512_var_s82, %c512) {kcert.stage = "s82_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s131, %s132, %s248, %ws_bn_512_var_s82, %c512) {kcert.stage = "s82_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s245, %s248, %s249, %s49, %s50, %s247, %c1003520) {kcert.stage = "s83_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s247, %s51, %s250, %c5120) {kcert.stage = "s85_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s136, %c1) {kcert.stage = "s86_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_8(%s250, %ws_bn_28672_a_s87, %ws_bn_28672_b_s87, %c512) {kcert.stage = "s87_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s250, %ws_bn_28672_a_s87, %ws_bn_28672_b_s87, %s253, %s254, %ws_bn_512_var_s87, %c512) {kcert.stage = "s87_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s134, %s135, %s253, %ws_bn_512_var_s87, %c512) {kcert.stage = "s87_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s250, %s253, %s254, %s52, %s53, %s252, %c1003520) {kcert.stage = "s88_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_5(%s252, %s54, %s255, %c5120) {kcert.stage = "s90_archived_conv_direct"} : (memref<1003520xf32>, memref<262144xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s139, %c1) {kcert.stage = "s91_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_8(%s255, %ws_bn_28672_a_s92, %ws_bn_28672_b_s92, %c512) {kcert.stage = "s92_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s255, %ws_bn_28672_a_s92, %ws_bn_28672_b_s92, %s258, %s259, %ws_bn_512_var_s92, %c512) {kcert.stage = "s92_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s137, %s138, %s258, %ws_bn_512_var_s92, %c512) {kcert.stage = "s92_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s255, %s258, %s259, %s55, %s56, %s257, %c1003520) {kcert.stage = "s93_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s257, %s57, %s260, %c5120) {kcert.stage = "s95_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s142, %c1) {kcert.stage = "s96_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_8(%s260, %ws_bn_28672_a_s97, %ws_bn_28672_b_s97, %c512) {kcert.stage = "s97_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s260, %ws_bn_28672_a_s97, %ws_bn_28672_b_s97, %s263, %s264, %ws_bn_512_var_s97, %c512) {kcert.stage = "s97_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s140, %s141, %s263, %ws_bn_512_var_s97, %c512) {kcert.stage = "s97_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s260, %s263, %s264, %s58, %s59, %s262, %c1003520) {kcert.stage = "s98_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_5(%s262, %s60, %s265, %c5120) {kcert.stage = "s100_archived_conv_direct"} : (memref<1003520xf32>, memref<262144xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s145, %c1) {kcert.stage = "s101_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_8(%s265, %ws_bn_28672_a_s102, %ws_bn_28672_b_s102, %c512) {kcert.stage = "s102_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s265, %ws_bn_28672_a_s102, %ws_bn_28672_b_s102, %s268, %s269, %ws_bn_512_var_s102, %c512) {kcert.stage = "s102_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s143, %s144, %s268, %ws_bn_512_var_s102, %c512) {kcert.stage = "s102_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s265, %s268, %s269, %s61, %s62, %s267, %c1003520) {kcert.stage = "s103_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s267, %s63, %s270, %c5120) {kcert.stage = "s105_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s148, %c1) {kcert.stage = "s106_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_8(%s270, %ws_bn_28672_a_s107, %ws_bn_28672_b_s107, %c512) {kcert.stage = "s107_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s270, %ws_bn_28672_a_s107, %ws_bn_28672_b_s107, %s273, %s274, %ws_bn_512_var_s107, %c512) {kcert.stage = "s107_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s146, %s147, %s273, %ws_bn_512_var_s107, %c512) {kcert.stage = "s107_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s270, %s273, %s274, %s64, %s65, %s272, %c1003520) {kcert.stage = "s108_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_5(%s272, %s66, %s275, %c5120) {kcert.stage = "s110_archived_conv_direct"} : (memref<1003520xf32>, memref<262144xf32>, memref<1003520xf32>, index) -> ()
    func.call @tensor_op(%s151, %c1) {kcert.stage = "s111_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_8(%s275, %ws_bn_28672_a_s112, %ws_bn_28672_b_s112, %c512) {kcert.stage = "s112_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s275, %ws_bn_28672_a_s112, %ws_bn_28672_b_s112, %s278, %s279, %ws_bn_512_var_s112, %c512) {kcert.stage = "s112_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_6(%s149, %s150, %s278, %ws_bn_512_var_s112, %c512) {kcert.stage = "s112_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s275, %s278, %s279, %s67, %s68, %s277, %c1003520) {kcert.stage = "s113_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_6(%s277, %s69, %s280, %c5120) {kcert.stage = "s115_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<250880xf32>, index) -> ()
    func.call @tensor_op(%s154, %c1) {kcert.stage = "s116_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_stats(%s280, %s283, %s284, %ws_bn_512_var_s117, %c512) {kcert.stage = "s117_archived_bn_stats_0"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_7(%s152, %s153, %s283, %ws_bn_512_var_s117, %c512) {kcert.stage = "s117_archived_bn_stats_1"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_7(%s280, %s283, %s284, %s70, %s71, %s282, %c250880) {kcert.stage = "s118_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_0(%s282, %ws_conv_col_262144_s120, %c262144) {kcert.stage = "s120_archived_conv_gemm_0"} : (memref<250880xf32>, memref<262144xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_262144_s120, %s72, %ws_conv_part_1048576_s120, %c1024, %c1024, %c256) {kcert.stage = "s120_archived_conv_gemm_1"} : (memref<262144xf32>, memref<524288xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_1048576_s120, %s285, %c10240) {kcert.stage = "s120_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @tensor_op(%s157, %c1) {kcert.stage = "s121_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_stats_0(%s285, %s288, %s289, %ws_bn_1024_var_s122, %c1024) {kcert.stage = "s122_archived_bn_stats_0"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_update_8(%s155, %s156, %s288, %ws_bn_1024_var_s122, %c1024) {kcert.stage = "s122_archived_bn_stats_1"} : (memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_8(%s285, %s288, %s289, %s73, %s74, %s287, %c501760) {kcert.stage = "s123_archived_bn_apply"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_folds_7(%s287, %s75, %s290, %c10240) {kcert.stage = "s125_archived_conv_folds"} : (memref<501760xf32>, memref<9216xf32>, memref<501760xf32>, index) -> ()
    func.call @tensor_op(%s160, %c1) {kcert.stage = "s126_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_stats_0(%s290, %s293, %s294, %ws_bn_1024_var_s127, %c1024) {kcert.stage = "s127_archived_bn_stats_0"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_update_8(%s158, %s159, %s293, %ws_bn_1024_var_s127, %c1024) {kcert.stage = "s127_archived_bn_stats_1"} : (memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_8(%s290, %s293, %s294, %s76, %s77, %s292, %c501760) {kcert.stage = "s128_archived_bn_apply"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_1(%s292, %ws_conv_col_524288_s130, %c524288) {kcert.stage = "s130_archived_conv_gemm_0"} : (memref<501760xf32>, memref<524288xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_524288_s130, %s78, %ws_conv_part_2097152_s130, %c2048, %c1024, %c256) {kcert.stage = "s130_archived_conv_gemm_1"} : (memref<524288xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_2097152_s130, %s295, %c10240) {kcert.stage = "s130_archived_conv_gemm_2"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @tensor_op(%s163, %c1) {kcert.stage = "s131_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_stats_0(%s295, %s298, %s299, %ws_bn_1024_var_s132, %c1024) {kcert.stage = "s132_archived_bn_stats_0"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_update_8(%s161, %s162, %s298, %ws_bn_1024_var_s132, %c1024) {kcert.stage = "s132_archived_bn_stats_1"} : (memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_8(%s295, %s298, %s299, %s79, %s80, %s297, %c501760) {kcert.stage = "s133_archived_bn_apply"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<501760xf32>, index) -> ()
    func.call @pool(%s297, %s300, %c10) {kcert.stage = "s135_archived_pool"} : (memref<501760xf32>, memref<10240xf32>, index) -> ()
    func.call @l3_addmm(%s300, %s81, %s301, %s82, %c10, %c1000, %c1024) {kcert.stage = "s136_archived_gemm_tiles"} : (memref<10240xf32>, memref<1024000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<1505280xf32>, %output: memref<3386880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c27 = arith.constant 27 : index
    %c112 = arith.constant 112 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c225 = arith.constant 225 : index
    %c223 = arith.constant 223 : index
    %c224 = arith.constant 224 : index
    %c150528 = arith.constant 150528 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c27 : index
      %bp = arith.divui %i, %c27 : index
      %b = arith.divui %bp, %c12544 : index
      %p = arith.remui %bp, %c12544 : index
      %oh = arith.divui %p, %c112 : index
      %ow = arith.remui %p, %c112 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c225 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c223 : index
      %ic_h = arith.remui %sh_h, %c224 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c225 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c223 : index
      %ic_w = arith.remui %sh_w, %c224 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c150528 : index
      %chan = arith.muli %icl, %c50176 : index
      %rowo = arith.muli %ic_h, %c224 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<1505280xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<3386880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<3386880xf32>, %b: memref<864xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 27 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 27 : index
    %rb = arith.constant 125440 : index
    %sb = arith.constant 27 : index
    %sa = arith.constant 27 : index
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
          %av = memref.load %a[%a_index] : memref<3386880xf32>
          %bv = memref.load %b[%b_index] : memref<864xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<4014080xf32>, %out: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c12544 : index
      %r = arith.divui %i, %c12544 : index
      %channel = arith.remui %r, %c32 : index
      %b = arith.divui %r, %c32 : index
      %bp0 = arith.muli %b, %c12544 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c32 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<4014080xf32>
      memref.store %v, %out[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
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

  func.func @bn_partials_shifted(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 401408 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<4014080xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<4014080xf32>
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

  func.func @bn_reduce_shifted(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 512 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<4014080xf32>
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
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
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

  func.func @bn_apply(%x: memref<4014080xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 32 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<4014080xf32>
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
      memref.store %tail0, %y[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds(%input: memref<4014080xf32>, %weight: memref<288xf32>, %output: memref<4014080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c1 = arith.constant 1 : index
    %c401408 = arith.constant 401408 : index
    %c12544 = arith.constant 12544 : index
    %c9 = arith.constant 9 : index
    %c112 = arith.constant 112 : index
    %c3 = arith.constant 3 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c32 : index
      %channel = arith.remui %r, %c32 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c401408 : index
      %gbase = arith.muli %group, %c12544 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c12544 : index
      scf.for %p = %zero to %c12544 step %one {
        %oh = arith.divui %p, %c112 : index
        %ow = arith.remui %p, %c112 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c113 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c111 : index
          %ic_h = arith.remui %sh_h, %c112 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c113 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c111 : index
          %ic_w = arith.remui %sh_w, %c112 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c12544 : index
          %rowo = arith.muli %ic_h, %c112 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<4014080xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<288xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<4014080xf32>, %weight: memref<2048xf32>, %output: memref<8028160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 12544 : index
    %batch_stride = arith.constant 401408 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 32 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 112 : index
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
          %x = memref.load %input[%address] : memref<4014080xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2048xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<8028160xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 802816 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<8028160xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<8028160xf32>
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

  func.func @bn_reduce_shifted_0(%x: memref<8028160xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<8028160xf32>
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

  func.func @bn_update_0(%running_mean: memref<64xf32>, %running_var: memref<64xf32>, %save_mean: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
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

  func.func @bn_apply_0(%x: memref<8028160xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<8028160xf32>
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
      memref.store %tail0, %y[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_0(%input: memref<8028160xf32>, %weight: memref<576xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c802816 = arith.constant 802816 : index
    %c12544 = arith.constant 12544 : index
    %c9 = arith.constant 9 : index
    %c3136 = arith.constant 3136 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %c112 = arith.constant 112 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c64 : index
      %channel = arith.remui %r, %c64 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c802816 : index
      %gbase = arith.muli %group, %c12544 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c3136 : index
      scf.for %p = %zero to %c3136 step %one {
        %oh = arith.divui %p, %c56 : index
        %ow = arith.remui %p, %c56 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c113 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c111 : index
          %ic_h = arith.remui %sh_h, %c112 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c113 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c111 : index
          %ic_w = arith.remui %sh_w, %c112 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c12544 : index
          %rowo = arith.muli %ic_h, %c112 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<8028160xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<576xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<2007040xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<2007040xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<14336xf32>
        memref.store %t2, %partial2[%out_index] : memref<14336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46F50000 : f32
    %fdegrees = arith.constant 0x46F4FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<2007040xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<14336xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<14336xf32>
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

  func.func @bn_update_1(%running_mean: memref<64xf32>, %running_var: memref<64xf32>, %save_mean: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46F50000 : f32
    %fdegrees = arith.constant 0x46F4FE00 : f32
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

  func.func @bn_apply_1(%x: memref<2007040xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2007040xf32>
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
      memref.store %tail0, %y[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<2007040xf32>, %weight: memref<8192xf32>, %output: memref<4014080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 56 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<8192xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<4014080xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 401408 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<4014080xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<4014080xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<28672xf32>
        memref.store %t2, %partial2[%out_index] : memref<28672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<4014080xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46F50000 : f32
    %fdegrees = arith.constant 0x46F4FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<4014080xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<28672xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<28672xf32>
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
    %fcount = arith.constant 0x46F50000 : f32
    %fdegrees = arith.constant 0x46F4FE00 : f32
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

  func.func @bn_apply_2(%x: memref<4014080xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<4014080xf32>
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
      memref.store %tail0, %y[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_1(%input: memref<4014080xf32>, %weight: memref<1152xf32>, %output: memref<4014080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c1 = arith.constant 1 : index
    %c401408 = arith.constant 401408 : index
    %c3136 = arith.constant 3136 : index
    %c9 = arith.constant 9 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c128 : index
      %channel = arith.remui %r, %c128 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c401408 : index
      %gbase = arith.muli %group, %c3136 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c3136 : index
      scf.for %p = %zero to %c3136 step %one {
        %oh = arith.divui %p, %c56 : index
        %ow = arith.remui %p, %c56 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c57 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c55 : index
          %ic_h = arith.remui %sh_h, %c56 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c57 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c55 : index
          %ic_w = arith.remui %sh_w, %c56 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c3136 : index
          %rowo = arith.muli %ic_h, %c56 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<4014080xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1152xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_1(%input: memref<4014080xf32>, %weight: memref<16384xf32>, %output: memref<4014080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 401408 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 56 : index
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
          %x = memref.load %input[%address] : memref<4014080xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_2(%input: memref<4014080xf32>, %weight: memref<1152xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c1 = arith.constant 1 : index
    %c401408 = arith.constant 401408 : index
    %c3136 = arith.constant 3136 : index
    %c9 = arith.constant 9 : index
    %c784 = arith.constant 784 : index
    %c28 = arith.constant 28 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c128 : index
      %channel = arith.remui %r, %c128 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c401408 : index
      %gbase = arith.muli %group, %c3136 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c784 : index
      scf.for %p = %zero to %c784 step %one {
        %oh = arith.divui %p, %c28 : index
        %ow = arith.remui %p, %c28 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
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
          %chan = arith.muli %icl, %c3136 : index
          %rowo = arith.muli %ic_h, %c56 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<4014080xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1152xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 100352 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1003520xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1003520xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<20480xf32>
        memref.store %t2, %partial2[%out_index] : memref<20480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 784 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45F50000 : f32
    %fdegrees = arith.constant 0x45F4F800 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<1003520xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<20480xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<20480xf32>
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

  func.func @bn_update_3(%running_mean: memref<128xf32>, %running_var: memref<128xf32>, %save_mean: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45F50000 : f32
    %fdegrees = arith.constant 0x45F4F800 : f32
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

  func.func @bn_apply_3(%x: memref<1003520xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1003520xf32>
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
      memref.store %tail0, %y[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<1003520xf32>, %weight: memref<32768xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 28 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<32768xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<2007040xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<2007040xf32>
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

  func.func @bn_reduce_shifted_4(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 784 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45F50000 : f32
    %fdegrees = arith.constant 0x45F4F800 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<2007040xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<256xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<256xf32>
        memref.store %var, %variance[%slot_index] : memref<256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_4(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45F50000 : f32
    %fdegrees = arith.constant 0x45F4F800 : f32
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

  func.func @bn_apply_4(%x: memref<2007040xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2007040xf32>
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
      memref.store %tail0, %y[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_3(%input: memref<2007040xf32>, %weight: memref<2304xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c1 = arith.constant 1 : index
    %c200704 = arith.constant 200704 : index
    %c784 = arith.constant 784 : index
    %c9 = arith.constant 9 : index
    %c28 = arith.constant 28 : index
    %c3 = arith.constant 3 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c256 : index
      %channel = arith.remui %r, %c256 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c200704 : index
      %gbase = arith.muli %group, %c784 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c784 : index
      scf.for %p = %zero to %c784 step %one {
        %oh = arith.divui %p, %c28 : index
        %ow = arith.remui %p, %c28 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c29 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c27 : index
          %ic_h = arith.remui %sh_h, %c28 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c29 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c27 : index
          %ic_w = arith.remui %sh_w, %c28 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c784 : index
          %rowo = arith.muli %ic_h, %c28 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<2007040xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<2304xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_3(%input: memref<2007040xf32>, %weight: memref<65536xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 28 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<65536xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_5(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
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
        %center = memref.load %x[%plane] : memref<2007040xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<2007040xf32>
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

  func.func @conv_folds_4(%input: memref<2007040xf32>, %weight: memref<2304xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c1 = arith.constant 1 : index
    %c200704 = arith.constant 200704 : index
    %c784 = arith.constant 784 : index
    %c9 = arith.constant 9 : index
    %c196 = arith.constant 196 : index
    %c14 = arith.constant 14 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c256 : index
      %channel = arith.remui %r, %c256 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c200704 : index
      %gbase = arith.muli %group, %c784 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %oh = arith.divui %p, %c14 : index
        %ow = arith.remui %p, %c14 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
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
          %chan = arith.muli %icl, %c784 : index
          %rowo = arith.muli %ic_h, %c28 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<2007040xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<2304xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_6(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 50176 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<501760xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<501760xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<14336xf32>
        memref.store %t2, %partial2[%out_index] : memref<14336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_5(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 56 : index
    %hw = arith.constant 196 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<501760xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<14336xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<14336xf32>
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

  func.func @bn_update_5(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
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

  func.func @bn_apply_5(%x: memref<501760xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<501760xf32>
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
      memref.store %tail0, %y[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<501760xf32>, %weight: memref<131072xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 512 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 50176 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 14 : index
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
          %x = memref.load %input[%address] : memref<501760xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<131072xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_7(%x: memref<1003520xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 100352 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1003520xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1003520xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<28672xf32>
        memref.store %t2, %partial2[%out_index] : memref<28672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_6(%x: memref<1003520xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 56 : index
    %hw = arith.constant 196 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<1003520xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<28672xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<28672xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_6(%running_mean: memref<512xf32>, %running_var: memref<512xf32>, %save_mean: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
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

  func.func @bn_apply_6(%x: memref<1003520xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 512 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1003520xf32>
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
      memref.store %tail0, %y[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_5(%input: memref<1003520xf32>, %weight: memref<4608xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    %c196 = arith.constant 196 : index
    %c9 = arith.constant 9 : index
    %c14 = arith.constant 14 : index
    %c3 = arith.constant 3 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c512 : index
      %channel = arith.remui %r, %c512 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c100352 : index
      %gbase = arith.muli %group, %c196 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %oh = arith.divui %p, %c14 : index
        %ow = arith.remui %p, %c14 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c15 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c13 : index
          %ic_h = arith.remui %sh_h, %c14 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c15 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c13 : index
          %ic_w = arith.remui %sh_w, %c14 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c196 : index
          %rowo = arith.muli %ic_h, %c14 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<1003520xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<4608xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_5(%input: memref<1003520xf32>, %weight: memref<262144xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 512 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 14 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<262144xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_8(%x: memref<1003520xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 100352 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1003520xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1003520xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<28672xf32>
        memref.store %t2, %partial2[%out_index] : memref<28672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_6(%input: memref<1003520xf32>, %weight: memref<4608xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    %c196 = arith.constant 196 : index
    %c9 = arith.constant 9 : index
    %c49 = arith.constant 49 : index
    %c7 = arith.constant 7 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c512 : index
      %channel = arith.remui %r, %c512 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c100352 : index
      %gbase = arith.muli %group, %c196 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %oh = arith.divui %p, %c7 : index
        %ow = arith.remui %p, %c7 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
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
          %chan = arith.muli %icl, %c196 : index
          %rowo = arith.muli %ic_h, %c14 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<1003520xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<4608xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<250880xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 25088 : index
    %d = arith.constant 490 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43F50000 : f32
    %fdegrees = arith.constant 0x43F48000 : f32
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
          %s_v = memref.load %x[%s_a] : memref<250880xf32>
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
          %q_v = memref.load %x[%q_a] : memref<250880xf32>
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

  func.func @bn_update_7(%running_mean: memref<512xf32>, %running_var: memref<512xf32>, %save_mean: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43F50000 : f32
    %fdegrees = arith.constant 0x43F48000 : f32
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

  func.func @bn_apply_7(%x: memref<250880xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<250880xf32>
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
      memref.store %tail0, %y[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_0(%input: memref<250880xf32>, %output: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c512 = arith.constant 512 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c25088 = arith.constant 25088 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c512 : index
      %bp = arith.divui %i, %c512 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c25088 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<250880xf32>
      memref.store %xl, %output[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<262144xf32>, %b: memref<524288xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 512 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 256 : index
    %sa = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<524288xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<1048576xf32>, %out: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c1024 = arith.constant 1024 : index
    %c49 = arith.constant 49 : index
    %c524288 = arith.constant 524288 : index
    %c2 = arith.constant 2 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c1024 : index
      %b = arith.divui %r, %c1024 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c1024 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c2 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c524288 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<1048576xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_0(%x: memref<501760xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %variance: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 50176 : index
    %d = arith.constant 490 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43F50000 : f32
    %fdegrees = arith.constant 0x43F48000 : f32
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
          %s_v = memref.load %x[%s_a] : memref<501760xf32>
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
          %q_v = memref.load %x[%q_a] : memref<501760xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_update_8(%running_mean: memref<1024xf32>, %running_var: memref<1024xf32>, %save_mean: memref<1024xf32>, %variance: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43F50000 : f32
    %fdegrees = arith.constant 0x43F48000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<1024xf32>
      %mean = memref.load %save_mean[%i] : memref<1024xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<1024xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<1024xf32>
      %old_var = memref.load %running_var[%i] : memref<1024xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<1024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_8(%x: memref<501760xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 1024 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<501760xf32>
      %mean = memref.load %save_mean[%channel] : memref<1024xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1024xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1024xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1024xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_7(%input: memref<501760xf32>, %weight: memref<9216xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c1 = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c49 = arith.constant 49 : index
    %c9 = arith.constant 9 : index
    %c7 = arith.constant 7 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1024 : index
      %channel = arith.remui %r, %c1024 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c50176 : index
      %gbase = arith.muli %group, %c49 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %oh = arith.divui %p, %c7 : index
        %ow = arith.remui %p, %c7 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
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
          %chan = arith.muli %icl, %c49 : index
          %rowo = arith.muli %ic_h, %c7 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<501760xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<9216xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_1(%input: memref<501760xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c1024 = arith.constant 1024 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c1024 : index
      %bp = arith.divui %i, %c1024 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c50176 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<501760xf32>
      memref.store %xl, %output[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<524288xf32>, %b: memref<1048576xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 1024 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 256 : index
    %sa = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<524288xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_1(%w: memref<2097152xf32>, %out: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c1024 = arith.constant 1024 : index
    %c49 = arith.constant 49 : index
    %c524288 = arith.constant 524288 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c1024 : index
      %b = arith.divui %r, %c1024 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c1024 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c524288 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<2097152xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%input: memref<501760xf32>, %output: memref<10240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 7 : index
    %width = arith.constant 7 : index
    %plane = arith.constant 49 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1024 : index
    %outer_pitch = arith.constant 50176 : index
    %output_width = arith.constant 1 : index
    %window_width = arith.constant 7 : index
    %window_count = arith.constant 49 : index
    %stride_h = arith.constant 7 : index
    %stride_w = arith.constant 7 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x42440000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {
          %channel = arith.divui %position, %outputs : index
          %local_out = arith.remui %position, %outputs : index
          %channel_base = arith.muli %channel, %plane : index
          %plane_base = arith.addi %base, %channel_base : index
          %row = arith.divui %local_out, %output_width : index
          %column = arith.remui %local_out, %output_width : index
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
          %address = arith.addi %plane_base, %local : index
          %loaded = memref.load %input[%address] : memref<501760xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<10240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm(%a: memref<10240xf32>, %b: memref<1024000xf32>, %c: memref<10000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<10240xf32>
          %bv = memref.load %b[%b_index] : memref<1024000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1000xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<10000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
