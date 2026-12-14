module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s164: memref<1505280xf32>, %s0: memref<864xf32>, %s85: memref<1xi64>, %s88: memref<1xi64>, %s91: memref<1xi64>, %s94: memref<1xi64>, %s97: memref<1xi64>, %s100: memref<1xi64>, %s103: memref<1xi64>, %s106: memref<1xi64>, %s109: memref<1xi64>, %s112: memref<1xi64>, %s115: memref<1xi64>, %s118: memref<1xi64>, %s121: memref<1xi64>, %s124: memref<1xi64>, %s127: memref<1xi64>, %s130: memref<1xi64>, %s133: memref<1xi64>, %s136: memref<1xi64>, %s139: memref<1xi64>, %s142: memref<1xi64>, %s145: memref<1xi64>, %s148: memref<1xi64>, %s151: memref<1xi64>, %s154: memref<1xi64>, %s157: memref<1xi64>, %s160: memref<1xi64>, %s163: memref<1xi64>, %s83: memref<32xf32>, %s84: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s3: memref<288xf32>, %s86: memref<32xf32>, %s87: memref<32xf32>, %s4: memref<32xf32>, %s5: memref<32xf32>, %s172: memref<4014080xf32>, %s6: memref<2048xf32>, %s89: memref<64xf32>, %s90: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %s9: memref<576xf32>, %s92: memref<64xf32>, %s93: memref<64xf32>, %s10: memref<64xf32>, %s11: memref<64xf32>, %s182: memref<2007040xf32>, %s12: memref<8192xf32>, %s95: memref<128xf32>, %s96: memref<128xf32>, %s13: memref<128xf32>, %s14: memref<128xf32>, %s15: memref<1152xf32>, %s98: memref<128xf32>, %s99: memref<128xf32>, %s16: memref<128xf32>, %s17: memref<128xf32>, %s192: memref<4014080xf32>, %s18: memref<16384xf32>, %s101: memref<128xf32>, %s102: memref<128xf32>, %s19: memref<128xf32>, %s20: memref<128xf32>, %s21: memref<1152xf32>, %s104: memref<128xf32>, %s105: memref<128xf32>, %s22: memref<128xf32>, %s23: memref<128xf32>, %s202: memref<1003520xf32>, %s24: memref<32768xf32>, %s107: memref<256xf32>, %s108: memref<256xf32>, %s25: memref<256xf32>, %s26: memref<256xf32>, %s27: memref<2304xf32>, %s110: memref<256xf32>, %s111: memref<256xf32>, %s28: memref<256xf32>, %s29: memref<256xf32>, %s212: memref<2007040xf32>, %s30: memref<65536xf32>, %s113: memref<256xf32>, %s114: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %s33: memref<2304xf32>, %s116: memref<256xf32>, %s117: memref<256xf32>, %s34: memref<256xf32>, %s35: memref<256xf32>, %s222: memref<501760xf32>, %s36: memref<131072xf32>, %s119: memref<512xf32>, %s120: memref<512xf32>, %s37: memref<512xf32>, %s38: memref<512xf32>, %s39: memref<4608xf32>, %s122: memref<512xf32>, %s123: memref<512xf32>, %s40: memref<512xf32>, %s41: memref<512xf32>, %s232: memref<1003520xf32>, %s42: memref<262144xf32>, %s125: memref<512xf32>, %s126: memref<512xf32>, %s43: memref<512xf32>, %s44: memref<512xf32>, %s45: memref<4608xf32>, %s128: memref<512xf32>, %s129: memref<512xf32>, %s46: memref<512xf32>, %s47: memref<512xf32>, %s242: memref<1003520xf32>, %s48: memref<262144xf32>, %s131: memref<512xf32>, %s132: memref<512xf32>, %s49: memref<512xf32>, %s50: memref<512xf32>, %s51: memref<4608xf32>, %s134: memref<512xf32>, %s135: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s252: memref<1003520xf32>, %s54: memref<262144xf32>, %s137: memref<512xf32>, %s138: memref<512xf32>, %s55: memref<512xf32>, %s56: memref<512xf32>, %s57: memref<4608xf32>, %s140: memref<512xf32>, %s141: memref<512xf32>, %s58: memref<512xf32>, %s59: memref<512xf32>, %s262: memref<1003520xf32>, %s60: memref<262144xf32>, %s143: memref<512xf32>, %s144: memref<512xf32>, %s61: memref<512xf32>, %s62: memref<512xf32>, %s63: memref<4608xf32>, %s146: memref<512xf32>, %s147: memref<512xf32>, %s64: memref<512xf32>, %s65: memref<512xf32>, %s272: memref<1003520xf32>, %s66: memref<262144xf32>, %s149: memref<512xf32>, %s150: memref<512xf32>, %s67: memref<512xf32>, %s68: memref<512xf32>, %s69: memref<4608xf32>, %s152: memref<512xf32>, %s153: memref<512xf32>, %s70: memref<512xf32>, %s71: memref<512xf32>, %ws_conv_col_262144_s97: memref<262144xf32>, %s72: memref<524288xf32>, %s155: memref<1024xf32>, %s156: memref<1024xf32>, %s73: memref<1024xf32>, %s74: memref<1024xf32>, %s75: memref<9216xf32>, %s158: memref<1024xf32>, %s159: memref<1024xf32>, %s76: memref<1024xf32>, %s77: memref<1024xf32>, %ws_conv_col_524288_s105: memref<524288xf32>, %s78: memref<1048576xf32>, %s161: memref<1024xf32>, %s162: memref<1024xf32>, %s79: memref<1024xf32>, %s80: memref<1024xf32>, %s81: memref<1024000xf32>, %s82: memref<1000xf32>, %s301: memref<10000xf32>) {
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
    %c3136 = arith.constant 3136 : index
    %c128 = arith.constant 128 : index
    %c1003520 = arith.constant 1003520 : index
    %c2560 = arith.constant 2560 : index
    %c784 = arith.constant 784 : index
    %c256 = arith.constant 256 : index
    %c501760 = arith.constant 501760 : index
    %c5120 = arith.constant 5120 : index
    %c196 = arith.constant 196 : index
    %c512 = arith.constant 512 : index
    %c250880 = arith.constant 250880 : index
    %c262144 = arith.constant 262144 : index
    %c1024 = arith.constant 1024 : index
    %c10240 = arith.constant 10240 : index
    %c524288 = arith.constant 524288 : index
    %c10 = arith.constant 10 : index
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
    %ws_bn_16384_a_s6 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s6 = memref.alloc() : memref<16384xf32>
    %s173 = memref.alloc() : memref<32xf32>
    %s174 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s6 = memref.alloc() : memref<32xf32>
    %s175 = memref.alloc() : memref<8028160xf32>
    %ws_bn_32768_a_s10 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s10 = memref.alloc() : memref<32768xf32>
    %s178 = memref.alloc() : memref<64xf32>
    %s179 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s10 = memref.alloc() : memref<64xf32>
    %s177 = memref.alloc() : memref<8028160xf32>
    %s180 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s14 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s14 = memref.alloc() : memref<14336xf32>
    %s183 = memref.alloc() : memref<64xf32>
    %s184 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s14 = memref.alloc() : memref<64xf32>
    %s185 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s18 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s18 = memref.alloc() : memref<28672xf32>
    %s188 = memref.alloc() : memref<128xf32>
    %s189 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s18 = memref.alloc() : memref<128xf32>
    %s187 = memref.alloc() : memref<4014080xf32>
    %s190 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s22 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s22 = memref.alloc() : memref<28672xf32>
    %s193 = memref.alloc() : memref<128xf32>
    %s194 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s22 = memref.alloc() : memref<128xf32>
    %s195 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s26 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s26 = memref.alloc() : memref<28672xf32>
    %s198 = memref.alloc() : memref<128xf32>
    %s199 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s26 = memref.alloc() : memref<128xf32>
    %s197 = memref.alloc() : memref<4014080xf32>
    %s200 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s30 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s30 = memref.alloc() : memref<20480xf32>
    %s203 = memref.alloc() : memref<128xf32>
    %s204 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s30 = memref.alloc() : memref<128xf32>
    %s205 = memref.alloc() : memref<2007040xf32>
    %ws_bn_40960_a_s34 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s34 = memref.alloc() : memref<40960xf32>
    %s208 = memref.alloc() : memref<256xf32>
    %s209 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s34 = memref.alloc() : memref<256xf32>
    %s207 = memref.alloc() : memref<2007040xf32>
    %s210 = memref.alloc() : memref<2007040xf32>
    %ws_bn_8192_a_s38 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s38 = memref.alloc() : memref<8192xf32>
    %s213 = memref.alloc() : memref<256xf32>
    %s214 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s38 = memref.alloc() : memref<256xf32>
    %s215 = memref.alloc() : memref<2007040xf32>
    %ws_bn_40960_a_s42 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s42 = memref.alloc() : memref<40960xf32>
    %s218 = memref.alloc() : memref<256xf32>
    %s219 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s42 = memref.alloc() : memref<256xf32>
    %s217 = memref.alloc() : memref<2007040xf32>
    %s220 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s46 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s46 = memref.alloc() : memref<14336xf32>
    %s223 = memref.alloc() : memref<256xf32>
    %s224 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s46 = memref.alloc() : memref<256xf32>
    %s225 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s50 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s50 = memref.alloc() : memref<28672xf32>
    %s228 = memref.alloc() : memref<512xf32>
    %s229 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s50 = memref.alloc() : memref<512xf32>
    %s227 = memref.alloc() : memref<1003520xf32>
    %s230 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s54 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s54 = memref.alloc() : memref<28672xf32>
    %s233 = memref.alloc() : memref<512xf32>
    %s234 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s54 = memref.alloc() : memref<512xf32>
    %s235 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s58 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s58 = memref.alloc() : memref<28672xf32>
    %s238 = memref.alloc() : memref<512xf32>
    %s239 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s58 = memref.alloc() : memref<512xf32>
    %s237 = memref.alloc() : memref<1003520xf32>
    %s240 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s62 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s62 = memref.alloc() : memref<28672xf32>
    %s243 = memref.alloc() : memref<512xf32>
    %s244 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s62 = memref.alloc() : memref<512xf32>
    %s245 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s66 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s66 = memref.alloc() : memref<28672xf32>
    %s248 = memref.alloc() : memref<512xf32>
    %s249 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s66 = memref.alloc() : memref<512xf32>
    %s247 = memref.alloc() : memref<1003520xf32>
    %s250 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s70 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s70 = memref.alloc() : memref<28672xf32>
    %s253 = memref.alloc() : memref<512xf32>
    %s254 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s70 = memref.alloc() : memref<512xf32>
    %s255 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s74 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s74 = memref.alloc() : memref<28672xf32>
    %s258 = memref.alloc() : memref<512xf32>
    %s259 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s74 = memref.alloc() : memref<512xf32>
    %s257 = memref.alloc() : memref<1003520xf32>
    %s260 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s78 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s78 = memref.alloc() : memref<28672xf32>
    %s263 = memref.alloc() : memref<512xf32>
    %s264 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s78 = memref.alloc() : memref<512xf32>
    %s265 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s82 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s82 = memref.alloc() : memref<28672xf32>
    %s268 = memref.alloc() : memref<512xf32>
    %s269 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s82 = memref.alloc() : memref<512xf32>
    %s267 = memref.alloc() : memref<1003520xf32>
    %s270 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s86 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s86 = memref.alloc() : memref<28672xf32>
    %s273 = memref.alloc() : memref<512xf32>
    %s274 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s86 = memref.alloc() : memref<512xf32>
    %s275 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s90 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s90 = memref.alloc() : memref<28672xf32>
    %s278 = memref.alloc() : memref<512xf32>
    %s279 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s90 = memref.alloc() : memref<512xf32>
    %s277 = memref.alloc() : memref<1003520xf32>
    %s280 = memref.alloc() : memref<250880xf32>
    %ws_bn_17920_a_s94 = memref.alloc() : memref<17920xf32>
    %ws_bn_17920_b_s94 = memref.alloc() : memref<17920xf32>
    %s283 = memref.alloc() : memref<512xf32>
    %s284 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s94 = memref.alloc() : memref<512xf32>
    %s282 = memref.alloc() : memref<250880xf32>
    %ws_conv_part_1048576_s97 = memref.alloc() : memref<1048576xf32>
    %s285 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s98 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s98 = memref.alloc() : memref<14336xf32>
    %s288 = memref.alloc() : memref<1024xf32>
    %s289 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s98 = memref.alloc() : memref<1024xf32>
    %s287 = memref.alloc() : memref<501760xf32>
    %s290 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s102 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s102 = memref.alloc() : memref<14336xf32>
    %s293 = memref.alloc() : memref<1024xf32>
    %s294 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s102 = memref.alloc() : memref<1024xf32>
    %s292 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s105 = memref.alloc() : memref<1048576xf32>
    %s295 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s106 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s106 = memref.alloc() : memref<14336xf32>
    %s298 = memref.alloc() : memref<1024xf32>
    %s299 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s106 = memref.alloc() : memref<1024xf32>
    %s297 = memref.alloc() : memref<501760xf32>
    %s300 = memref.alloc() : memref<10240xf32>
    func.call @conv_im2col(%s164, %ws_conv_col_3386880_s0, %c3386880) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<1505280xf32>, memref<3386880xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_3386880_s0, %s0, %ws_conv_part_4014080_s0, %c125440, %c32, %c27) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<3386880xf32>, memref<864xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_4014080_s0, %s165, %c4014080) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s85, %s88, %s91, %s94, %s97, %s100, %s103, %s106, %s109, %s112, %s115, %s118, %s121, %s124, %s127, %s130, %s133, %s136, %s139, %s142, %s145, %s148, %s151, %s154, %s157, %s160, %s163, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s165, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s165, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s168, %s169, %ws_bn_32_var_s2, %s83, %s84, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s165, %s168, %s169, %s1, %s2, %s167, %c4014080) {kcert.stage = "s3_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds(%s167, %s3, %s170, %c320) {kcert.stage = "s5_archived_conv_folds"} : (memref<4014080xf32>, memref<288xf32>, memref<4014080xf32>, index) -> ()
    func.call @bn_partials_shifted(%s170, %ws_bn_16384_a_s6, %ws_bn_16384_b_s6, %c32) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s170, %ws_bn_16384_a_s6, %ws_bn_16384_b_s6, %s173, %s174, %ws_bn_32_var_s6, %c32) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s86, %s87, %s173, %ws_bn_32_var_s6, %c32) {kcert.stage = "s6_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s170, %s173, %s174, %s4, %s5, %s172, %c4014080) {kcert.stage = "s7_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv2d(%s172, %s6, %s175, %c640) {kcert.stage = "s9_archived_conv_tf32"} : (memref<4014080xf32>, memref<2048xf32>, memref<8028160xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s175, %ws_bn_32768_a_s10, %ws_bn_32768_b_s10, %c64) {kcert.stage = "s10_archived_bn_stats_0"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s175, %ws_bn_32768_a_s10, %ws_bn_32768_b_s10, %s178, %s179, %ws_bn_64_var_s10, %c64) {kcert.stage = "s10_archived_bn_stats_1"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s89, %s90, %s178, %ws_bn_64_var_s10, %c64) {kcert.stage = "s10_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s175, %s178, %s179, %s7, %s8, %s177, %c8028160) {kcert.stage = "s11_archived_bn_apply"} : (memref<8028160xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_folds_0(%s177, %s9, %s180, %c640) {kcert.stage = "s13_archived_conv_folds"} : (memref<8028160xf32>, memref<576xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s180, %ws_bn_14336_a_s14, %ws_bn_14336_b_s14, %c64) {kcert.stage = "s14_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s180, %ws_bn_14336_a_s14, %ws_bn_14336_b_s14, %s183, %s184, %ws_bn_64_var_s14, %c64) {kcert.stage = "s14_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_1(%s92, %s93, %s183, %ws_bn_64_var_s14, %c64) {kcert.stage = "s14_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s180, %s183, %s184, %s10, %s11, %s182, %c2007040) {kcert.stage = "s15_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s12, %s182, %s185, %c1280, %c3136, %c64) {kcert.stage = "s17_archived_conv_1x1_tf32"} : (memref<8192xf32>, memref<2007040xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s185, %ws_bn_28672_a_s18, %ws_bn_28672_b_s18, %c128) {kcert.stage = "s18_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s185, %ws_bn_28672_a_s18, %ws_bn_28672_b_s18, %s188, %s189, %ws_bn_128_var_s18, %s95, %s96, %c128) {kcert.stage = "s18_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s185, %s188, %s189, %s13, %s14, %s187, %c4014080) {kcert.stage = "s19_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds_1(%s187, %s15, %s190, %c1280) {kcert.stage = "s21_archived_conv_folds"} : (memref<4014080xf32>, memref<1152xf32>, memref<4014080xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s190, %ws_bn_28672_a_s22, %ws_bn_28672_b_s22, %c128) {kcert.stage = "s22_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s190, %ws_bn_28672_a_s22, %ws_bn_28672_b_s22, %s193, %s194, %ws_bn_128_var_s22, %s98, %s99, %c128) {kcert.stage = "s22_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s190, %s193, %s194, %s16, %s17, %s192, %c4014080) {kcert.stage = "s23_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%s18, %s192, %s195, %c1280, %c3136, %c128) {kcert.stage = "s25_archived_conv_1x1_tf32"} : (memref<16384xf32>, memref<4014080xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s195, %ws_bn_28672_a_s26, %ws_bn_28672_b_s26, %c128) {kcert.stage = "s26_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s195, %ws_bn_28672_a_s26, %ws_bn_28672_b_s26, %s198, %s199, %ws_bn_128_var_s26, %s101, %s102, %c128) {kcert.stage = "s26_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s195, %s198, %s199, %s19, %s20, %s197, %c4014080) {kcert.stage = "s27_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds_2(%s197, %s21, %s200, %c1280) {kcert.stage = "s29_archived_conv_folds"} : (memref<4014080xf32>, memref<1152xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s200, %ws_bn_20480_a_s30, %ws_bn_20480_b_s30, %c128) {kcert.stage = "s30_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s200, %ws_bn_20480_a_s30, %ws_bn_20480_b_s30, %s203, %s204, %ws_bn_128_var_s30, %s104, %s105, %c128) {kcert.stage = "s30_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_3(%s200, %s203, %s204, %s22, %s23, %s202, %c1003520) {kcert.stage = "s31_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s24, %s202, %s205, %c2560, %c784, %c128) {kcert.stage = "s33_archived_conv_1x1_tf32"} : (memref<32768xf32>, memref<1003520xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s205, %ws_bn_40960_a_s34, %ws_bn_40960_b_s34, %c256) {kcert.stage = "s34_archived_bn_stats_0"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s205, %ws_bn_40960_a_s34, %ws_bn_40960_b_s34, %s208, %s209, %ws_bn_256_var_s34, %s107, %s108, %c256) {kcert.stage = "s34_archived_bn_stats_1"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s205, %s208, %s209, %s25, %s26, %s207, %c2007040) {kcert.stage = "s35_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_folds_3(%s207, %s27, %s210, %c2560) {kcert.stage = "s37_archived_conv_folds"} : (memref<2007040xf32>, memref<2304xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_5(%s210, %ws_bn_8192_a_s38, %ws_bn_8192_b_s38, %c256) {kcert.stage = "s38_archived_bn_stats_0"} : (memref<2007040xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s210, %ws_bn_8192_a_s38, %ws_bn_8192_b_s38, %s213, %s214, %ws_bn_256_var_s38, %c256) {kcert.stage = "s38_archived_bn_stats_1"} : (memref<2007040xf32>, memref<8192xf32>, memref<8192xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s110, %s111, %s213, %ws_bn_256_var_s38, %c256) {kcert.stage = "s38_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s210, %s213, %s214, %s28, %s29, %s212, %c2007040) {kcert.stage = "s39_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s30, %s212, %s215, %c2560, %c784, %c256) {kcert.stage = "s41_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<2007040xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s215, %ws_bn_40960_a_s42, %ws_bn_40960_b_s42, %c256) {kcert.stage = "s42_archived_bn_stats_0"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s215, %ws_bn_40960_a_s42, %ws_bn_40960_b_s42, %s218, %s219, %ws_bn_256_var_s42, %c256) {kcert.stage = "s42_archived_bn_stats_1"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s113, %s114, %s218, %ws_bn_256_var_s42, %c256) {kcert.stage = "s42_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s215, %s218, %s219, %s31, %s32, %s217, %c2007040) {kcert.stage = "s43_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_folds_4(%s217, %s33, %s220, %c2560) {kcert.stage = "s45_archived_conv_folds"} : (memref<2007040xf32>, memref<2304xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s220, %ws_bn_14336_a_s46, %ws_bn_14336_b_s46, %c256) {kcert.stage = "s46_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s220, %ws_bn_14336_a_s46, %ws_bn_14336_b_s46, %s223, %s224, %ws_bn_256_var_s46, %c256) {kcert.stage = "s46_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_3(%s116, %s117, %s223, %ws_bn_256_var_s46, %c256) {kcert.stage = "s46_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_5(%s220, %s223, %s224, %s34, %s35, %s222, %c501760) {kcert.stage = "s47_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_3(%s36, %s222, %s225, %c5120, %c196, %c256) {kcert.stage = "s49_archived_conv_1x1_tf32"} : (memref<131072xf32>, memref<501760xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s225, %ws_bn_28672_a_s50, %ws_bn_28672_b_s50, %c512) {kcert.stage = "s50_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s225, %ws_bn_28672_a_s50, %ws_bn_28672_b_s50, %s228, %s229, %ws_bn_512_var_s50, %s119, %s120, %c512) {kcert.stage = "s50_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s225, %s228, %s229, %s37, %s38, %s227, %c1003520) {kcert.stage = "s51_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s227, %s39, %s230, %c5120) {kcert.stage = "s53_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s230, %ws_bn_28672_a_s54, %ws_bn_28672_b_s54, %c512) {kcert.stage = "s54_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s230, %ws_bn_28672_a_s54, %ws_bn_28672_b_s54, %s233, %s234, %ws_bn_512_var_s54, %s122, %s123, %c512) {kcert.stage = "s54_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s230, %s233, %s234, %s40, %s41, %s232, %c1003520) {kcert.stage = "s55_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s42, %s232, %s235, %c5120, %c196, %c512) {kcert.stage = "s57_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<1003520xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s235, %ws_bn_28672_a_s58, %ws_bn_28672_b_s58, %c512) {kcert.stage = "s58_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s235, %ws_bn_28672_a_s58, %ws_bn_28672_b_s58, %s238, %s239, %ws_bn_512_var_s58, %s125, %s126, %c512) {kcert.stage = "s58_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s235, %s238, %s239, %s43, %s44, %s237, %c1003520) {kcert.stage = "s59_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s237, %s45, %s240, %c5120) {kcert.stage = "s61_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s240, %ws_bn_28672_a_s62, %ws_bn_28672_b_s62, %c512) {kcert.stage = "s62_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s240, %ws_bn_28672_a_s62, %ws_bn_28672_b_s62, %s243, %s244, %ws_bn_512_var_s62, %s128, %s129, %c512) {kcert.stage = "s62_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s240, %s243, %s244, %s46, %s47, %s242, %c1003520) {kcert.stage = "s63_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s48, %s242, %s245, %c5120, %c196, %c512) {kcert.stage = "s65_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<1003520xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s245, %ws_bn_28672_a_s66, %ws_bn_28672_b_s66, %c512) {kcert.stage = "s66_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s245, %ws_bn_28672_a_s66, %ws_bn_28672_b_s66, %s248, %s249, %ws_bn_512_var_s66, %s131, %s132, %c512) {kcert.stage = "s66_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s245, %s248, %s249, %s49, %s50, %s247, %c1003520) {kcert.stage = "s67_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s247, %s51, %s250, %c5120) {kcert.stage = "s69_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s250, %ws_bn_28672_a_s70, %ws_bn_28672_b_s70, %c512) {kcert.stage = "s70_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s250, %ws_bn_28672_a_s70, %ws_bn_28672_b_s70, %s253, %s254, %ws_bn_512_var_s70, %s134, %s135, %c512) {kcert.stage = "s70_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s250, %s253, %s254, %s52, %s53, %s252, %c1003520) {kcert.stage = "s71_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s54, %s252, %s255, %c5120, %c196, %c512) {kcert.stage = "s73_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<1003520xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s255, %ws_bn_28672_a_s74, %ws_bn_28672_b_s74, %c512) {kcert.stage = "s74_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s255, %ws_bn_28672_a_s74, %ws_bn_28672_b_s74, %s258, %s259, %ws_bn_512_var_s74, %s137, %s138, %c512) {kcert.stage = "s74_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s255, %s258, %s259, %s55, %s56, %s257, %c1003520) {kcert.stage = "s75_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s257, %s57, %s260, %c5120) {kcert.stage = "s77_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s260, %ws_bn_28672_a_s78, %ws_bn_28672_b_s78, %c512) {kcert.stage = "s78_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s260, %ws_bn_28672_a_s78, %ws_bn_28672_b_s78, %s263, %s264, %ws_bn_512_var_s78, %s140, %s141, %c512) {kcert.stage = "s78_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s260, %s263, %s264, %s58, %s59, %s262, %c1003520) {kcert.stage = "s79_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s60, %s262, %s265, %c5120, %c196, %c512) {kcert.stage = "s81_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<1003520xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s265, %ws_bn_28672_a_s82, %ws_bn_28672_b_s82, %c512) {kcert.stage = "s82_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s265, %ws_bn_28672_a_s82, %ws_bn_28672_b_s82, %s268, %s269, %ws_bn_512_var_s82, %s143, %s144, %c512) {kcert.stage = "s82_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s265, %s268, %s269, %s61, %s62, %s267, %c1003520) {kcert.stage = "s83_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_5(%s267, %s63, %s270, %c5120) {kcert.stage = "s85_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s270, %ws_bn_28672_a_s86, %ws_bn_28672_b_s86, %c512) {kcert.stage = "s86_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s270, %ws_bn_28672_a_s86, %ws_bn_28672_b_s86, %s273, %s274, %ws_bn_512_var_s86, %s146, %s147, %c512) {kcert.stage = "s86_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s270, %s273, %s274, %s64, %s65, %s272, %c1003520) {kcert.stage = "s87_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s66, %s272, %s275, %c5120, %c196, %c512) {kcert.stage = "s89_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<1003520xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s275, %ws_bn_28672_a_s90, %ws_bn_28672_b_s90, %c512) {kcert.stage = "s90_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s275, %ws_bn_28672_a_s90, %ws_bn_28672_b_s90, %s278, %s279, %ws_bn_512_var_s90, %s149, %s150, %c512) {kcert.stage = "s90_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s275, %s278, %s279, %s67, %s68, %s277, %c1003520) {kcert.stage = "s91_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_folds_6(%s277, %s69, %s280, %c5120) {kcert.stage = "s93_archived_conv_folds"} : (memref<1003520xf32>, memref<4608xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_8(%s280, %ws_bn_17920_a_s94, %ws_bn_17920_b_s94, %c512) {kcert.stage = "s94_archived_bn_stats_0"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s280, %ws_bn_17920_a_s94, %ws_bn_17920_b_s94, %s283, %s284, %ws_bn_512_var_s94, %s152, %s153, %c512) {kcert.stage = "s94_archived_bn_stats_1"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_7(%s280, %s283, %s284, %s70, %s71, %s282, %c250880) {kcert.stage = "s95_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_0(%s282, %ws_conv_col_262144_s97, %c262144) {kcert.stage = "s97_archived_conv_gemm_0"} : (memref<250880xf32>, memref<262144xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_262144_s97, %s72, %ws_conv_part_1048576_s97, %c1024, %c1024, %c256) {kcert.stage = "s97_archived_conv_gemm_1"} : (memref<262144xf32>, memref<524288xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_1048576_s97, %s285, %c10240) {kcert.stage = "s97_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s285, %ws_bn_14336_a_s98, %ws_bn_14336_b_s98, %c1024) {kcert.stage = "s98_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s285, %ws_bn_14336_a_s98, %ws_bn_14336_b_s98, %s288, %s289, %ws_bn_1024_var_s98, %s155, %s156, %c1024) {kcert.stage = "s98_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_8(%s285, %s288, %s289, %s73, %s74, %s287, %c501760) {kcert.stage = "s99_archived_bn_apply"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_folds_7(%s287, %s75, %s290, %c10240) {kcert.stage = "s101_archived_conv_folds"} : (memref<501760xf32>, memref<9216xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s290, %ws_bn_14336_a_s102, %ws_bn_14336_b_s102, %c1024) {kcert.stage = "s102_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s290, %ws_bn_14336_a_s102, %ws_bn_14336_b_s102, %s293, %s294, %ws_bn_1024_var_s102, %s158, %s159, %c1024) {kcert.stage = "s102_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_8(%s290, %s293, %s294, %s76, %s77, %s292, %c501760) {kcert.stage = "s103_archived_bn_apply"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_1(%s292, %ws_conv_col_524288_s105, %c524288) {kcert.stage = "s105_archived_conv_gemm_0"} : (memref<501760xf32>, memref<524288xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_524288_s105, %s78, %ws_conv_part_1048576_s105, %c1024, %c1024, %c512) {kcert.stage = "s105_archived_conv_gemm_1"} : (memref<524288xf32>, memref<1048576xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_1048576_s105, %s295, %c10240) {kcert.stage = "s105_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s295, %ws_bn_14336_a_s106, %ws_bn_14336_b_s106, %c1024) {kcert.stage = "s106_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s295, %ws_bn_14336_a_s106, %ws_bn_14336_b_s106, %s298, %s299, %ws_bn_1024_var_s106, %s161, %s162, %c1024) {kcert.stage = "s106_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_8(%s295, %s298, %s299, %s79, %s80, %s297, %c501760) {kcert.stage = "s107_archived_bn_apply"} : (memref<501760xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<501760xf32>, index) -> ()
    func.call @pool(%s297, %s300, %c10) {kcert.stage = "s109_archived_pool"} : (memref<501760xf32>, memref<10240xf32>, index) -> ()
    func.call @gemm_warp(%s300, %s81, %s82, %s301, %c10) {kcert.stage = "s110_archived_gemm_warp"} : (memref<10240xf32>, memref<1024000xf32>, memref<1000xf32>, memref<10000xf32>, index) -> ()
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

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %buf18: memref<1xi64>, %buf19: memref<1xi64>, %buf20: memref<1xi64>, %buf21: memref<1xi64>, %buf22: memref<1xi64>, %buf23: memref<1xi64>, %buf24: memref<1xi64>, %buf25: memref<1xi64>, %buf26: memref<1xi64>, %count: index) {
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
    %scalar20 = arith.constant 1 : i64
    %scalar21 = arith.constant 1 : i64
    %scalar22 = arith.constant 1 : i64
    %scalar23 = arith.constant 1 : i64
    %scalar24 = arith.constant 1 : i64
    %scalar25 = arith.constant 1 : i64
    %scalar26 = arith.constant 1 : i64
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
      %x20 = memref.load %buf20[%i] : memref<1xi64>
      %r20 = arith.addi %x20, %scalar20 : i64
      memref.store %r20, %buf20[%i] : memref<1xi64>
      %x21 = memref.load %buf21[%i] : memref<1xi64>
      %r21 = arith.addi %x21, %scalar21 : i64
      memref.store %r21, %buf21[%i] : memref<1xi64>
      %x22 = memref.load %buf22[%i] : memref<1xi64>
      %r22 = arith.addi %x22, %scalar22 : i64
      memref.store %r22, %buf22[%i] : memref<1xi64>
      %x23 = memref.load %buf23[%i] : memref<1xi64>
      %r23 = arith.addi %x23, %scalar23 : i64
      memref.store %r23, %buf23[%i] : memref<1xi64>
      %x24 = memref.load %buf24[%i] : memref<1xi64>
      %r24 = arith.addi %x24, %scalar24 : i64
      memref.store %r24, %buf24[%i] : memref<1xi64>
      %x25 = memref.load %buf25[%i] : memref<1xi64>
      %r25 = arith.addi %x25, %scalar25 : i64
      memref.store %r25, %buf25[%i] : memref<1xi64>
      %x26 = memref.load %buf26[%i] : memref<1xi64>
      %r26 = arith.addi %x26, %scalar26 : i64
      memref.store %r26, %buf26[%i] : memref<1xi64>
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

  func.func @bn_reduce_shifted(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %running_mean: memref<32xf32>, %running_var: memref<32xf32>, %count: index) {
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
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<32xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<32xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<32xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<32xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @bn_reduce_shifted_0(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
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
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<4014080xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2048xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<8028160xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 802816 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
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
        memref.store %t, %partial[%out_index] : memref<32768xf32>
        memref.store %t2, %partial2[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<8028160xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<8028160xf32>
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
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %four = arith.constant 4 : index
    %hw4 = arith.constant 784 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<2007040xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_q = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_q, %hw4 : index
          %p_r4 = arith.remui %p_q, %hw4 : index
          %p_r = arith.muli %p_r4, %four : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a0 = arith.addi %p_pb, %p_r : index
          %p_a1 = arith.addi %p_a0, %one : index
          %p_a2 = arith.addi %p_a0, %two : index
          %p_a3 = arith.addi %p_a0, %three : index
          %p_v0 = memref.load %x[%p_a0] : memref<2007040xf32>
          %p_v1 = memref.load %x[%p_a1] : memref<2007040xf32>
          %p_v2 = memref.load %x[%p_a2] : memref<2007040xf32>
          %p_v3 = memref.load %x[%p_a3] : memref<2007040xf32>
          %p_d0 = arith.subf %p_v0, %center : f32
          %p_p0 = arith.mulf %p_d0, %p_d0 : f32
          %p_s0 = arith.addf %acc, %p_d0 : f32
          %p_t0 = arith.addf %acc2, %p_p0 : f32
          %p_d1 = arith.subf %p_v1, %center : f32
          %p_p1 = arith.mulf %p_d1, %p_d1 : f32
          %p_s1 = arith.addf %p_s0, %p_d1 : f32
          %p_t1 = arith.addf %p_t0, %p_p1 : f32
          %p_d2 = arith.subf %p_v2, %center : f32
          %p_p2 = arith.mulf %p_d2, %p_d2 : f32
          %p_s2 = arith.addf %p_s1, %p_d2 : f32
          %p_t2 = arith.addf %p_t1, %p_p2 : f32
          %p_d3 = arith.subf %p_v3, %center : f32
          %p_p3 = arith.mulf %p_d3, %p_d3 : f32
          %p_next = arith.addf %p_s2, %p_d3 : f32
          %p_next2 = arith.addf %p_t2, %p_p3 : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<14336xf32>
        memref.store %t2, %partial2[%out_index] : memref<14336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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

  func.func @conv1x1_tf32_batched(%a: memref<8192xf32>, %b: memref<2007040xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 200704 : index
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
          %av = memref.load %a[%a_index] : memref<8192xf32>
          %bv = memref.load %b[%b_index] : memref<2007040xf32>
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
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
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

  func.func @bn_reduce_shifted_3(%x: memref<4014080xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @conv1x1_tf32_batched_0(%a: memref<16384xf32>, %b: memref<4014080xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 401408 : index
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
          %av = memref.load %a[%a_index] : memref<16384xf32>
          %bv = memref.load %b[%b_index] : memref<4014080xf32>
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
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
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

  func.func @bn_reduce_shifted_4(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @conv1x1_tf32_batched_1(%a: memref<32768xf32>, %b: memref<1003520xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 784 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 100352 : index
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
          %bv = memref.load %b[%b_index] : memref<1003520xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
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

  func.func @bn_reduce_shifted_5(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @bn_partials_shifted_5(%x: memref<2007040xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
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
        memref.store %t, %partial[%out_index] : memref<8192xf32>
        memref.store %t2, %partial2[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_6(%x: memref<2007040xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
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
        memref.store %mean, %save_mean[%slot_index] : memref<256xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<256xf32>
        memref.store %var, %variance[%slot_index] : memref<256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_2(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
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

  func.func @conv1x1_tf32_batched_2(%a: memref<65536xf32>, %b: memref<2007040xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 784 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 200704 : index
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
          %bv = memref.load %b[%b_index] : memref<2007040xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_7(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_8(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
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

  func.func @bn_update_3(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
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

  func.func @conv1x1_tf32_batched_3(%a: memref<131072xf32>, %b: memref<501760xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 50176 : index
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
          %bv = memref.load %b[%b_index] : memref<501760xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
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

  func.func @bn_reduce_shifted_9(%x: memref<1003520xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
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

  func.func @conv1x1_tf32_batched_4(%a: memref<262144xf32>, %b: memref<1003520xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 100352 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<1003520xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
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

  func.func @bn_partials_shifted_8(%x: memref<250880xf32>, %partial: memref<17920xf32>, %partial2: memref<17920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 25088 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<250880xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<250880xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<17920xf32>
        memref.store %t2, %partial2[%out_index] : memref<17920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_10(%x: memref<250880xf32>, %partial: memref<17920xf32>, %partial2: memref<17920xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 35 : index
    %hw = arith.constant 49 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43F50000 : f32
    %fdegrees = arith.constant 0x43F48000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<250880xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<17920xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<17920xf32>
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<524288xf32>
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

  func.func @bn_partials_shifted_9(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 50176 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 14 : index
    %per_plane = arith.constant 1 : index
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

  func.func @bn_reduce_shifted_11(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %variance: memref<1024xf32>, %running_mean: memref<1024xf32>, %running_var: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 14 : index
    %hw = arith.constant 49 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43F50000 : f32
    %fdegrees = arith.constant 0x43F48000 : f32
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @split_partials_1(%a: memref<524288xf32>, %b: memref<1048576xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 1024 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 512 : index
    %sa = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<524288xf32>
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
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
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

  func.func @gemm_warp(%x: memref<10240xf32>, %w: memref<1024000xf32>, %bias: memref<1000xf32>, %out: memref<10000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1000 : index
    %steps = arith.constant 32 : index
    %step_pitch = arith.constant 32 : index
    %x_pitch = arith.constant 1024 : index
    %w_pitch = arith.constant 1024 : index
    %column0 = arith.constant 0 : index
    %column1 = arith.constant 1 : index
    %column2 = arith.constant 2 : index
    %column3 = arith.constant 3 : index
    %column4 = arith.constant 4 : index
    %column5 = arith.constant 5 : index
    %column6 = arith.constant 6 : index
    %column7 = arith.constant 7 : index
    %column8 = arith.constant 8 : index
    %column9 = arith.constant 9 : index
    %column10 = arith.constant 10 : index
    %column11 = arith.constant 11 : index
    %column12 = arith.constant 12 : index
    %column13 = arith.constant 13 : index
    %column14 = arith.constant 14 : index
    %column15 = arith.constant 15 : index
    %column16 = arith.constant 16 : index
    %column17 = arith.constant 17 : index
    %column18 = arith.constant 18 : index
    %column19 = arith.constant 19 : index
    %column20 = arith.constant 20 : index
    %column21 = arith.constant 21 : index
    %column22 = arith.constant 22 : index
    %column23 = arith.constant 23 : index
    %column24 = arith.constant 24 : index
    %column25 = arith.constant 25 : index
    %column26 = arith.constant 26 : index
    %column27 = arith.constant 27 : index
    %column28 = arith.constant 28 : index
    %column29 = arith.constant 29 : index
    %column30 = arith.constant 30 : index
    %column31 = arith.constant 31 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %x_base = arith.muli %row, %x_pitch : index
      %out_base = arith.muli %row, %columns : index
      scf.for %col = %zero to %columns step %one {
        %w_base = arith.muli %col, %w_pitch : index
        %res_acc0, %res_acc1, %res_acc2, %res_acc3, %res_acc4, %res_acc5, %res_acc6, %res_acc7, %res_acc8, %res_acc9, %res_acc10, %res_acc11, %res_acc12, %res_acc13, %res_acc14, %res_acc15, %res_acc16, %res_acc17, %res_acc18, %res_acc19, %res_acc20, %res_acc21, %res_acc22, %res_acc23, %res_acc24, %res_acc25, %res_acc26, %res_acc27, %res_acc28, %res_acc29, %res_acc30, %res_acc31, %res_bacc0, %res_bacc1, %res_bacc2, %res_bacc3, %res_bacc4, %res_bacc5, %res_bacc6, %res_bacc7, %res_bacc8, %res_bacc9, %res_bacc10, %res_bacc11, %res_bacc12, %res_bacc13, %res_bacc14, %res_bacc15, %res_bacc16, %res_bacc17, %res_bacc18, %res_bacc19, %res_bacc20, %res_bacc21, %res_bacc22, %res_bacc23, %res_bacc24, %res_bacc25, %res_bacc26, %res_bacc27, %res_bacc28, %res_bacc29, %res_bacc30, %res_bacc31 = scf.for %step = %zero to %steps step %one iter_args(%acc0 = %initial, %acc1 = %initial, %acc2 = %initial, %acc3 = %initial, %acc4 = %initial, %acc5 = %initial, %acc6 = %initial, %acc7 = %initial, %acc8 = %initial, %acc9 = %initial, %acc10 = %initial, %acc11 = %initial, %acc12 = %initial, %acc13 = %initial, %acc14 = %initial, %acc15 = %initial, %acc16 = %initial, %acc17 = %initial, %acc18 = %initial, %acc19 = %initial, %acc20 = %initial, %acc21 = %initial, %acc22 = %initial, %acc23 = %initial, %acc24 = %initial, %acc25 = %initial, %acc26 = %initial, %acc27 = %initial, %acc28 = %initial, %acc29 = %initial, %acc30 = %initial, %acc31 = %initial, %bacc0 = %initial, %bacc1 = %initial, %bacc2 = %initial, %bacc3 = %initial, %bacc4 = %initial, %bacc5 = %initial, %bacc6 = %initial, %bacc7 = %initial, %bacc8 = %initial, %bacc9 = %initial, %bacc10 = %initial, %bacc11 = %initial, %bacc12 = %initial, %bacc13 = %initial, %bacc14 = %initial, %bacc15 = %initial, %bacc16 = %initial, %bacc17 = %initial, %bacc18 = %initial, %bacc19 = %initial, %bacc20 = %initial, %bacc21 = %initial, %bacc22 = %initial, %bacc23 = %initial, %bacc24 = %initial, %bacc25 = %initial, %bacc26 = %initial, %bacc27 = %initial, %bacc28 = %initial, %bacc29 = %initial, %bacc30 = %initial, %bacc31 = %initial) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %offset = arith.muli %step, %step_pitch : index
          %x_step = arith.addi %x_base, %offset : index
          %w_step = arith.addi %w_base, %offset : index
          %bv = memref.load %bias[%col] : memref<1000xf32>
          %xi0 = arith.addi %x_step, %column0 : index
          %wi0 = arith.addi %w_step, %column0 : index
          %xv0 = memref.load %x[%xi0] : memref<10240xf32>
          %wv0 = memref.load %w[%wi0] : memref<1024000xf32>
          %sum0 = math.fma %xv0, %wv0, %acc0 : f32
          %first0 = arith.cmpi eq, %column0, %zero : index
          %bsel0 = arith.select %first0, %bv, %initial : f32
          %xi1 = arith.addi %x_step, %column1 : index
          %wi1 = arith.addi %w_step, %column1 : index
          %xv1 = memref.load %x[%xi1] : memref<10240xf32>
          %wv1 = memref.load %w[%wi1] : memref<1024000xf32>
          %sum1 = math.fma %xv1, %wv1, %acc1 : f32
          %first1 = arith.cmpi eq, %column1, %zero : index
          %bsel1 = arith.select %first1, %bv, %initial : f32
          %xi2 = arith.addi %x_step, %column2 : index
          %wi2 = arith.addi %w_step, %column2 : index
          %xv2 = memref.load %x[%xi2] : memref<10240xf32>
          %wv2 = memref.load %w[%wi2] : memref<1024000xf32>
          %sum2 = math.fma %xv2, %wv2, %acc2 : f32
          %first2 = arith.cmpi eq, %column2, %zero : index
          %bsel2 = arith.select %first2, %bv, %initial : f32
          %xi3 = arith.addi %x_step, %column3 : index
          %wi3 = arith.addi %w_step, %column3 : index
          %xv3 = memref.load %x[%xi3] : memref<10240xf32>
          %wv3 = memref.load %w[%wi3] : memref<1024000xf32>
          %sum3 = math.fma %xv3, %wv3, %acc3 : f32
          %first3 = arith.cmpi eq, %column3, %zero : index
          %bsel3 = arith.select %first3, %bv, %initial : f32
          %xi4 = arith.addi %x_step, %column4 : index
          %wi4 = arith.addi %w_step, %column4 : index
          %xv4 = memref.load %x[%xi4] : memref<10240xf32>
          %wv4 = memref.load %w[%wi4] : memref<1024000xf32>
          %sum4 = math.fma %xv4, %wv4, %acc4 : f32
          %first4 = arith.cmpi eq, %column4, %zero : index
          %bsel4 = arith.select %first4, %bv, %initial : f32
          %xi5 = arith.addi %x_step, %column5 : index
          %wi5 = arith.addi %w_step, %column5 : index
          %xv5 = memref.load %x[%xi5] : memref<10240xf32>
          %wv5 = memref.load %w[%wi5] : memref<1024000xf32>
          %sum5 = math.fma %xv5, %wv5, %acc5 : f32
          %first5 = arith.cmpi eq, %column5, %zero : index
          %bsel5 = arith.select %first5, %bv, %initial : f32
          %xi6 = arith.addi %x_step, %column6 : index
          %wi6 = arith.addi %w_step, %column6 : index
          %xv6 = memref.load %x[%xi6] : memref<10240xf32>
          %wv6 = memref.load %w[%wi6] : memref<1024000xf32>
          %sum6 = math.fma %xv6, %wv6, %acc6 : f32
          %first6 = arith.cmpi eq, %column6, %zero : index
          %bsel6 = arith.select %first6, %bv, %initial : f32
          %xi7 = arith.addi %x_step, %column7 : index
          %wi7 = arith.addi %w_step, %column7 : index
          %xv7 = memref.load %x[%xi7] : memref<10240xf32>
          %wv7 = memref.load %w[%wi7] : memref<1024000xf32>
          %sum7 = math.fma %xv7, %wv7, %acc7 : f32
          %first7 = arith.cmpi eq, %column7, %zero : index
          %bsel7 = arith.select %first7, %bv, %initial : f32
          %xi8 = arith.addi %x_step, %column8 : index
          %wi8 = arith.addi %w_step, %column8 : index
          %xv8 = memref.load %x[%xi8] : memref<10240xf32>
          %wv8 = memref.load %w[%wi8] : memref<1024000xf32>
          %sum8 = math.fma %xv8, %wv8, %acc8 : f32
          %first8 = arith.cmpi eq, %column8, %zero : index
          %bsel8 = arith.select %first8, %bv, %initial : f32
          %xi9 = arith.addi %x_step, %column9 : index
          %wi9 = arith.addi %w_step, %column9 : index
          %xv9 = memref.load %x[%xi9] : memref<10240xf32>
          %wv9 = memref.load %w[%wi9] : memref<1024000xf32>
          %sum9 = math.fma %xv9, %wv9, %acc9 : f32
          %first9 = arith.cmpi eq, %column9, %zero : index
          %bsel9 = arith.select %first9, %bv, %initial : f32
          %xi10 = arith.addi %x_step, %column10 : index
          %wi10 = arith.addi %w_step, %column10 : index
          %xv10 = memref.load %x[%xi10] : memref<10240xf32>
          %wv10 = memref.load %w[%wi10] : memref<1024000xf32>
          %sum10 = math.fma %xv10, %wv10, %acc10 : f32
          %first10 = arith.cmpi eq, %column10, %zero : index
          %bsel10 = arith.select %first10, %bv, %initial : f32
          %xi11 = arith.addi %x_step, %column11 : index
          %wi11 = arith.addi %w_step, %column11 : index
          %xv11 = memref.load %x[%xi11] : memref<10240xf32>
          %wv11 = memref.load %w[%wi11] : memref<1024000xf32>
          %sum11 = math.fma %xv11, %wv11, %acc11 : f32
          %first11 = arith.cmpi eq, %column11, %zero : index
          %bsel11 = arith.select %first11, %bv, %initial : f32
          %xi12 = arith.addi %x_step, %column12 : index
          %wi12 = arith.addi %w_step, %column12 : index
          %xv12 = memref.load %x[%xi12] : memref<10240xf32>
          %wv12 = memref.load %w[%wi12] : memref<1024000xf32>
          %sum12 = math.fma %xv12, %wv12, %acc12 : f32
          %first12 = arith.cmpi eq, %column12, %zero : index
          %bsel12 = arith.select %first12, %bv, %initial : f32
          %xi13 = arith.addi %x_step, %column13 : index
          %wi13 = arith.addi %w_step, %column13 : index
          %xv13 = memref.load %x[%xi13] : memref<10240xf32>
          %wv13 = memref.load %w[%wi13] : memref<1024000xf32>
          %sum13 = math.fma %xv13, %wv13, %acc13 : f32
          %first13 = arith.cmpi eq, %column13, %zero : index
          %bsel13 = arith.select %first13, %bv, %initial : f32
          %xi14 = arith.addi %x_step, %column14 : index
          %wi14 = arith.addi %w_step, %column14 : index
          %xv14 = memref.load %x[%xi14] : memref<10240xf32>
          %wv14 = memref.load %w[%wi14] : memref<1024000xf32>
          %sum14 = math.fma %xv14, %wv14, %acc14 : f32
          %first14 = arith.cmpi eq, %column14, %zero : index
          %bsel14 = arith.select %first14, %bv, %initial : f32
          %xi15 = arith.addi %x_step, %column15 : index
          %wi15 = arith.addi %w_step, %column15 : index
          %xv15 = memref.load %x[%xi15] : memref<10240xf32>
          %wv15 = memref.load %w[%wi15] : memref<1024000xf32>
          %sum15 = math.fma %xv15, %wv15, %acc15 : f32
          %first15 = arith.cmpi eq, %column15, %zero : index
          %bsel15 = arith.select %first15, %bv, %initial : f32
          %xi16 = arith.addi %x_step, %column16 : index
          %wi16 = arith.addi %w_step, %column16 : index
          %xv16 = memref.load %x[%xi16] : memref<10240xf32>
          %wv16 = memref.load %w[%wi16] : memref<1024000xf32>
          %sum16 = math.fma %xv16, %wv16, %acc16 : f32
          %first16 = arith.cmpi eq, %column16, %zero : index
          %bsel16 = arith.select %first16, %bv, %initial : f32
          %xi17 = arith.addi %x_step, %column17 : index
          %wi17 = arith.addi %w_step, %column17 : index
          %xv17 = memref.load %x[%xi17] : memref<10240xf32>
          %wv17 = memref.load %w[%wi17] : memref<1024000xf32>
          %sum17 = math.fma %xv17, %wv17, %acc17 : f32
          %first17 = arith.cmpi eq, %column17, %zero : index
          %bsel17 = arith.select %first17, %bv, %initial : f32
          %xi18 = arith.addi %x_step, %column18 : index
          %wi18 = arith.addi %w_step, %column18 : index
          %xv18 = memref.load %x[%xi18] : memref<10240xf32>
          %wv18 = memref.load %w[%wi18] : memref<1024000xf32>
          %sum18 = math.fma %xv18, %wv18, %acc18 : f32
          %first18 = arith.cmpi eq, %column18, %zero : index
          %bsel18 = arith.select %first18, %bv, %initial : f32
          %xi19 = arith.addi %x_step, %column19 : index
          %wi19 = arith.addi %w_step, %column19 : index
          %xv19 = memref.load %x[%xi19] : memref<10240xf32>
          %wv19 = memref.load %w[%wi19] : memref<1024000xf32>
          %sum19 = math.fma %xv19, %wv19, %acc19 : f32
          %first19 = arith.cmpi eq, %column19, %zero : index
          %bsel19 = arith.select %first19, %bv, %initial : f32
          %xi20 = arith.addi %x_step, %column20 : index
          %wi20 = arith.addi %w_step, %column20 : index
          %xv20 = memref.load %x[%xi20] : memref<10240xf32>
          %wv20 = memref.load %w[%wi20] : memref<1024000xf32>
          %sum20 = math.fma %xv20, %wv20, %acc20 : f32
          %first20 = arith.cmpi eq, %column20, %zero : index
          %bsel20 = arith.select %first20, %bv, %initial : f32
          %xi21 = arith.addi %x_step, %column21 : index
          %wi21 = arith.addi %w_step, %column21 : index
          %xv21 = memref.load %x[%xi21] : memref<10240xf32>
          %wv21 = memref.load %w[%wi21] : memref<1024000xf32>
          %sum21 = math.fma %xv21, %wv21, %acc21 : f32
          %first21 = arith.cmpi eq, %column21, %zero : index
          %bsel21 = arith.select %first21, %bv, %initial : f32
          %xi22 = arith.addi %x_step, %column22 : index
          %wi22 = arith.addi %w_step, %column22 : index
          %xv22 = memref.load %x[%xi22] : memref<10240xf32>
          %wv22 = memref.load %w[%wi22] : memref<1024000xf32>
          %sum22 = math.fma %xv22, %wv22, %acc22 : f32
          %first22 = arith.cmpi eq, %column22, %zero : index
          %bsel22 = arith.select %first22, %bv, %initial : f32
          %xi23 = arith.addi %x_step, %column23 : index
          %wi23 = arith.addi %w_step, %column23 : index
          %xv23 = memref.load %x[%xi23] : memref<10240xf32>
          %wv23 = memref.load %w[%wi23] : memref<1024000xf32>
          %sum23 = math.fma %xv23, %wv23, %acc23 : f32
          %first23 = arith.cmpi eq, %column23, %zero : index
          %bsel23 = arith.select %first23, %bv, %initial : f32
          %xi24 = arith.addi %x_step, %column24 : index
          %wi24 = arith.addi %w_step, %column24 : index
          %xv24 = memref.load %x[%xi24] : memref<10240xf32>
          %wv24 = memref.load %w[%wi24] : memref<1024000xf32>
          %sum24 = math.fma %xv24, %wv24, %acc24 : f32
          %first24 = arith.cmpi eq, %column24, %zero : index
          %bsel24 = arith.select %first24, %bv, %initial : f32
          %xi25 = arith.addi %x_step, %column25 : index
          %wi25 = arith.addi %w_step, %column25 : index
          %xv25 = memref.load %x[%xi25] : memref<10240xf32>
          %wv25 = memref.load %w[%wi25] : memref<1024000xf32>
          %sum25 = math.fma %xv25, %wv25, %acc25 : f32
          %first25 = arith.cmpi eq, %column25, %zero : index
          %bsel25 = arith.select %first25, %bv, %initial : f32
          %xi26 = arith.addi %x_step, %column26 : index
          %wi26 = arith.addi %w_step, %column26 : index
          %xv26 = memref.load %x[%xi26] : memref<10240xf32>
          %wv26 = memref.load %w[%wi26] : memref<1024000xf32>
          %sum26 = math.fma %xv26, %wv26, %acc26 : f32
          %first26 = arith.cmpi eq, %column26, %zero : index
          %bsel26 = arith.select %first26, %bv, %initial : f32
          %xi27 = arith.addi %x_step, %column27 : index
          %wi27 = arith.addi %w_step, %column27 : index
          %xv27 = memref.load %x[%xi27] : memref<10240xf32>
          %wv27 = memref.load %w[%wi27] : memref<1024000xf32>
          %sum27 = math.fma %xv27, %wv27, %acc27 : f32
          %first27 = arith.cmpi eq, %column27, %zero : index
          %bsel27 = arith.select %first27, %bv, %initial : f32
          %xi28 = arith.addi %x_step, %column28 : index
          %wi28 = arith.addi %w_step, %column28 : index
          %xv28 = memref.load %x[%xi28] : memref<10240xf32>
          %wv28 = memref.load %w[%wi28] : memref<1024000xf32>
          %sum28 = math.fma %xv28, %wv28, %acc28 : f32
          %first28 = arith.cmpi eq, %column28, %zero : index
          %bsel28 = arith.select %first28, %bv, %initial : f32
          %xi29 = arith.addi %x_step, %column29 : index
          %wi29 = arith.addi %w_step, %column29 : index
          %xv29 = memref.load %x[%xi29] : memref<10240xf32>
          %wv29 = memref.load %w[%wi29] : memref<1024000xf32>
          %sum29 = math.fma %xv29, %wv29, %acc29 : f32
          %first29 = arith.cmpi eq, %column29, %zero : index
          %bsel29 = arith.select %first29, %bv, %initial : f32
          %xi30 = arith.addi %x_step, %column30 : index
          %wi30 = arith.addi %w_step, %column30 : index
          %xv30 = memref.load %x[%xi30] : memref<10240xf32>
          %wv30 = memref.load %w[%wi30] : memref<1024000xf32>
          %sum30 = math.fma %xv30, %wv30, %acc30 : f32
          %first30 = arith.cmpi eq, %column30, %zero : index
          %bsel30 = arith.select %first30, %bv, %initial : f32
          %xi31 = arith.addi %x_step, %column31 : index
          %wi31 = arith.addi %w_step, %column31 : index
          %xv31 = memref.load %x[%xi31] : memref<10240xf32>
          %wv31 = memref.load %w[%wi31] : memref<1024000xf32>
          %sum31 = math.fma %xv31, %wv31, %acc31 : f32
          %first31 = arith.cmpi eq, %column31, %zero : index
          %bsel31 = arith.select %first31, %bv, %initial : f32
          scf.yield %sum0, %sum1, %sum2, %sum3, %sum4, %sum5, %sum6, %sum7, %sum8, %sum9, %sum10, %sum11, %sum12, %sum13, %sum14, %sum15, %sum16, %sum17, %sum18, %sum19, %sum20, %sum21, %sum22, %sum23, %sum24, %sum25, %sum26, %sum27, %sum28, %sum29, %sum30, %sum31, %bsel0, %bsel1, %bsel2, %bsel3, %bsel4, %bsel5, %bsel6, %bsel7, %bsel8, %bsel9, %bsel10, %bsel11, %bsel12, %bsel13, %bsel14, %bsel15, %bsel16, %bsel17, %bsel18, %bsel19, %bsel20, %bsel21, %bsel22, %bsel23, %bsel24, %bsel25, %bsel26, %bsel27, %bsel28, %bsel29, %bsel30, %bsel31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "k"}
        %tree_acc0_0 = arith.addf %res_acc0, %res_acc16 : f32
        %tree_acc0_1 = arith.addf %res_acc1, %res_acc17 : f32
        %tree_acc0_2 = arith.addf %res_acc2, %res_acc18 : f32
        %tree_acc0_3 = arith.addf %res_acc3, %res_acc19 : f32
        %tree_acc0_4 = arith.addf %res_acc4, %res_acc20 : f32
        %tree_acc0_5 = arith.addf %res_acc5, %res_acc21 : f32
        %tree_acc0_6 = arith.addf %res_acc6, %res_acc22 : f32
        %tree_acc0_7 = arith.addf %res_acc7, %res_acc23 : f32
        %tree_acc0_8 = arith.addf %res_acc8, %res_acc24 : f32
        %tree_acc0_9 = arith.addf %res_acc9, %res_acc25 : f32
        %tree_acc0_10 = arith.addf %res_acc10, %res_acc26 : f32
        %tree_acc0_11 = arith.addf %res_acc11, %res_acc27 : f32
        %tree_acc0_12 = arith.addf %res_acc12, %res_acc28 : f32
        %tree_acc0_13 = arith.addf %res_acc13, %res_acc29 : f32
        %tree_acc0_14 = arith.addf %res_acc14, %res_acc30 : f32
        %tree_acc0_15 = arith.addf %res_acc15, %res_acc31 : f32
        %tree_acc1_0 = arith.addf %tree_acc0_0, %tree_acc0_8 : f32
        %tree_acc1_1 = arith.addf %tree_acc0_1, %tree_acc0_9 : f32
        %tree_acc1_2 = arith.addf %tree_acc0_2, %tree_acc0_10 : f32
        %tree_acc1_3 = arith.addf %tree_acc0_3, %tree_acc0_11 : f32
        %tree_acc1_4 = arith.addf %tree_acc0_4, %tree_acc0_12 : f32
        %tree_acc1_5 = arith.addf %tree_acc0_5, %tree_acc0_13 : f32
        %tree_acc1_6 = arith.addf %tree_acc0_6, %tree_acc0_14 : f32
        %tree_acc1_7 = arith.addf %tree_acc0_7, %tree_acc0_15 : f32
        %tree_acc2_0 = arith.addf %tree_acc1_0, %tree_acc1_4 : f32
        %tree_acc2_1 = arith.addf %tree_acc1_1, %tree_acc1_5 : f32
        %tree_acc2_2 = arith.addf %tree_acc1_2, %tree_acc1_6 : f32
        %tree_acc2_3 = arith.addf %tree_acc1_3, %tree_acc1_7 : f32
        %tree_acc3_0 = arith.addf %tree_acc2_0, %tree_acc2_2 : f32
        %tree_acc3_1 = arith.addf %tree_acc2_1, %tree_acc2_3 : f32
        %tree_acc4_0 = arith.addf %tree_acc3_0, %tree_acc3_1 : f32
        %tree_bacc0_0 = arith.addf %res_bacc0, %res_bacc16 : f32
        %tree_bacc0_1 = arith.addf %res_bacc1, %res_bacc17 : f32
        %tree_bacc0_2 = arith.addf %res_bacc2, %res_bacc18 : f32
        %tree_bacc0_3 = arith.addf %res_bacc3, %res_bacc19 : f32
        %tree_bacc0_4 = arith.addf %res_bacc4, %res_bacc20 : f32
        %tree_bacc0_5 = arith.addf %res_bacc5, %res_bacc21 : f32
        %tree_bacc0_6 = arith.addf %res_bacc6, %res_bacc22 : f32
        %tree_bacc0_7 = arith.addf %res_bacc7, %res_bacc23 : f32
        %tree_bacc0_8 = arith.addf %res_bacc8, %res_bacc24 : f32
        %tree_bacc0_9 = arith.addf %res_bacc9, %res_bacc25 : f32
        %tree_bacc0_10 = arith.addf %res_bacc10, %res_bacc26 : f32
        %tree_bacc0_11 = arith.addf %res_bacc11, %res_bacc27 : f32
        %tree_bacc0_12 = arith.addf %res_bacc12, %res_bacc28 : f32
        %tree_bacc0_13 = arith.addf %res_bacc13, %res_bacc29 : f32
        %tree_bacc0_14 = arith.addf %res_bacc14, %res_bacc30 : f32
        %tree_bacc0_15 = arith.addf %res_bacc15, %res_bacc31 : f32
        %tree_bacc1_0 = arith.addf %tree_bacc0_0, %tree_bacc0_8 : f32
        %tree_bacc1_1 = arith.addf %tree_bacc0_1, %tree_bacc0_9 : f32
        %tree_bacc1_2 = arith.addf %tree_bacc0_2, %tree_bacc0_10 : f32
        %tree_bacc1_3 = arith.addf %tree_bacc0_3, %tree_bacc0_11 : f32
        %tree_bacc1_4 = arith.addf %tree_bacc0_4, %tree_bacc0_12 : f32
        %tree_bacc1_5 = arith.addf %tree_bacc0_5, %tree_bacc0_13 : f32
        %tree_bacc1_6 = arith.addf %tree_bacc0_6, %tree_bacc0_14 : f32
        %tree_bacc1_7 = arith.addf %tree_bacc0_7, %tree_bacc0_15 : f32
        %tree_bacc2_0 = arith.addf %tree_bacc1_0, %tree_bacc1_4 : f32
        %tree_bacc2_1 = arith.addf %tree_bacc1_1, %tree_bacc1_5 : f32
        %tree_bacc2_2 = arith.addf %tree_bacc1_2, %tree_bacc1_6 : f32
        %tree_bacc2_3 = arith.addf %tree_bacc1_3, %tree_bacc1_7 : f32
        %tree_bacc3_0 = arith.addf %tree_bacc2_0, %tree_bacc2_2 : f32
        %tree_bacc3_1 = arith.addf %tree_bacc2_1, %tree_bacc2_3 : f32
        %tree_bacc4_0 = arith.addf %tree_bacc3_0, %tree_bacc3_1 : f32
        %x0 = arith.addf %tree_acc4_0, %tree_bacc4_0 : f32
        %out_index = arith.addi %out_base, %col : index
        memref.store %x0, %out[%out_index] : memref<10000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
