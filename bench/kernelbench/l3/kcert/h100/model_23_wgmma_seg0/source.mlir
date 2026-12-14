module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s140: memref<1728000xf32>, %s0: memref<864xf32>, %s73: memref<1xi64>, %s76: memref<1xi64>, %s79: memref<1xi64>, %s82: memref<1xi64>, %s85: memref<1xi64>, %s88: memref<1xi64>, %s91: memref<1xi64>, %s94: memref<1xi64>, %s97: memref<1xi64>, %s100: memref<1xi64>, %s103: memref<1xi64>, %s106: memref<1xi64>, %s109: memref<1xi64>, %s112: memref<1xi64>, %s115: memref<1xi64>, %s118: memref<1xi64>, %s121: memref<1xi64>, %s124: memref<1xi64>, %s127: memref<1xi64>, %s130: memref<1xi64>, %s133: memref<1xi64>, %s136: memref<1xi64>, %s139: memref<1xi64>, %s71: memref<32xf32>, %s72: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s146: memref<4608000xf32>, %s3: memref<1024xf32>, %s74: memref<32xf32>, %s75: memref<32xf32>, %s4: memref<32xf32>, %s5: memref<32xf32>, %s6: memref<288xf32>, %s77: memref<32xf32>, %s78: memref<32xf32>, %s7: memref<32xf32>, %s8: memref<32xf32>, %s9: memref<512xf32>, %s80: memref<16xf32>, %s81: memref<16xf32>, %s10: memref<16xf32>, %s11: memref<16xf32>, %s159: memref<2304000xf32>, %s12: memref<1536xf32>, %s83: memref<96xf32>, %s84: memref<96xf32>, %s13: memref<96xf32>, %s14: memref<96xf32>, %s15: memref<864xf32>, %s86: memref<96xf32>, %s87: memref<96xf32>, %s16: memref<96xf32>, %s17: memref<96xf32>, %s169: memref<3456000xf32>, %s18: memref<2304xf32>, %s89: memref<24xf32>, %s90: memref<24xf32>, %s19: memref<24xf32>, %s20: memref<24xf32>, %s174: memref<864000xf32>, %s21: memref<3456xf32>, %s92: memref<144xf32>, %s93: memref<144xf32>, %s22: memref<144xf32>, %s23: memref<144xf32>, %s24: memref<1296xf32>, %s95: memref<144xf32>, %s96: memref<144xf32>, %s25: memref<144xf32>, %s26: memref<144xf32>, %s184: memref<1296000xf32>, %s27: memref<5760xf32>, %s98: memref<40xf32>, %s99: memref<40xf32>, %s28: memref<40xf32>, %s29: memref<40xf32>, %s189: memref<360000xf32>, %s30: memref<9600xf32>, %s101: memref<240xf32>, %s102: memref<240xf32>, %s31: memref<240xf32>, %s32: memref<240xf32>, %s33: memref<2160xf32>, %s104: memref<240xf32>, %s105: memref<240xf32>, %s34: memref<240xf32>, %s35: memref<240xf32>, %s36: memref<19200xf32>, %s107: memref<80xf32>, %s108: memref<80xf32>, %s37: memref<80xf32>, %s38: memref<80xf32>, %s39: memref<38400xf32>, %s110: memref<480xf32>, %s111: memref<480xf32>, %s40: memref<480xf32>, %s41: memref<480xf32>, %s42: memref<4320xf32>, %s113: memref<480xf32>, %s114: memref<480xf32>, %s43: memref<480xf32>, %s44: memref<480xf32>, %s45: memref<53760xf32>, %s116: memref<112xf32>, %s117: memref<112xf32>, %s46: memref<112xf32>, %s47: memref<112xf32>, %s219: memref<252000xf32>, %s48: memref<75264xf32>, %s119: memref<672xf32>, %s120: memref<672xf32>, %s49: memref<672xf32>, %s50: memref<672xf32>, %s51: memref<6048xf32>, %s122: memref<672xf32>, %s123: memref<672xf32>, %s52: memref<672xf32>, %s53: memref<672xf32>, %s54: memref<129024xf32>, %s125: memref<192xf32>, %s126: memref<192xf32>, %s55: memref<192xf32>, %s56: memref<192xf32>, %s57: memref<221184xf32>, %s128: memref<1152xf32>, %s129: memref<1152xf32>, %s58: memref<1152xf32>, %s59: memref<1152xf32>, %s60: memref<10368xf32>, %s131: memref<1152xf32>, %s132: memref<1152xf32>, %s61: memref<1152xf32>, %s62: memref<1152xf32>, %ws_conv_col_737280_s79: memref<737280xf32>, %s63: memref<368640xf32>, %s134: memref<320xf32>, %s135: memref<320xf32>, %s64: memref<320xf32>, %s65: memref<320xf32>, %ws_conv_col_204800_s82: memref<204800xf32>, %s66: memref<409600xf32>, %s137: memref<1280xf32>, %s138: memref<1280xf32>, %s67: memref<1280xf32>, %s68: memref<1280xf32>, %s69: memref<1280000xf32>, %s259: memref<10000xf32>, %s70: memref<1000xf32>) {
    %c3888000 = arith.constant 3888000 : index
    %c144000 = arith.constant 144000 : index
    %c32 = arith.constant 32 : index
    %c27 = arith.constant 27 : index
    %c4608000 = arith.constant 4608000 : index
    %c1 = arith.constant 1 : index
    %c320 = arith.constant 320 : index
    %c5120 = arith.constant 5120 : index
    %c160 = arith.constant 160 : index
    %c14400 = arith.constant 14400 : index
    %c16 = arith.constant 16 : index
    %c2304000 = arith.constant 2304000 : index
    %c960 = arith.constant 960 : index
    %c96 = arith.constant 96 : index
    %c13824000 = arith.constant 13824000 : index
    %c3456000 = arith.constant 3456000 : index
    %c240 = arith.constant 240 : index
    %c24 = arith.constant 24 : index
    %c864000 = arith.constant 864000 : index
    %c1440 = arith.constant 1440 : index
    %c3600 = arith.constant 3600 : index
    %c144 = arith.constant 144 : index
    %c5184000 = arith.constant 5184000 : index
    %c1296000 = arith.constant 1296000 : index
    %c400 = arith.constant 400 : index
    %c40 = arith.constant 40 : index
    %c360000 = arith.constant 360000 : index
    %c2400 = arith.constant 2400 : index
    %c900 = arith.constant 900 : index
    %c2160000 = arith.constant 2160000 : index
    %c540000 = arith.constant 540000 : index
    %c800 = arith.constant 800 : index
    %c80 = arith.constant 80 : index
    %c180000 = arith.constant 180000 : index
    %c384000 = arith.constant 384000 : index
    %c4800 = arith.constant 4800 : index
    %c225 = arith.constant 225 : index
    %c480 = arith.constant 480 : index
    %c1080000 = arith.constant 1080000 : index
    %c1120 = arith.constant 1120 : index
    %c112 = arith.constant 112 : index
    %c252000 = arith.constant 252000 : index
    %c6720 = arith.constant 6720 : index
    %c672 = arith.constant 672 : index
    %c1512000 = arith.constant 1512000 : index
    %c430080 = arith.constant 430080 : index
    %c2560 = arith.constant 2560 : index
    %c192 = arith.constant 192 : index
    %c168 = arith.constant 168 : index
    %c1920 = arith.constant 1920 : index
    %c122880 = arith.constant 122880 : index
    %c11520 = arith.constant 11520 : index
    %c1152 = arith.constant 1152 : index
    %c737280 = arith.constant 737280 : index
    %c288 = arith.constant 288 : index
    %c3200 = arith.constant 3200 : index
    %c204800 = arith.constant 204800 : index
    %c640 = arith.constant 640 : index
    %c1280 = arith.constant 1280 : index
    %c819200 = arith.constant 819200 : index
    %c10 = arith.constant 10 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_col_3888000_s0 = memref.alloc() : memref<3888000xf32>
    %ws_conv_part_4608000_s0 = memref.alloc() : memref<4608000xf32>
    %s141 = memref.alloc() : memref<4608000xf32>
    %ws_bn_15360_a_s2 = memref.alloc() : memref<15360xf32>
    %ws_bn_15360_b_s2 = memref.alloc() : memref<15360xf32>
    %s144 = memref.alloc() : memref<32xf32>
    %s145 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s2 = memref.alloc() : memref<32xf32>
    %s147 = memref.alloc() : memref<4608000xf32>
    %ws_bn_15360_a_s6 = memref.alloc() : memref<15360xf32>
    %ws_bn_15360_b_s6 = memref.alloc() : memref<15360xf32>
    %s150 = memref.alloc() : memref<32xf32>
    %s151 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s6 = memref.alloc() : memref<32xf32>
    %s149 = memref.alloc() : memref<4608000xf32>
    %s152 = memref.alloc() : memref<4608000xf32>
    %ws_bn_15360_a_s10 = memref.alloc() : memref<15360xf32>
    %ws_bn_15360_b_s10 = memref.alloc() : memref<15360xf32>
    %s155 = memref.alloc() : memref<32xf32>
    %s156 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s10 = memref.alloc() : memref<32xf32>
    %s154 = memref.alloc() : memref<4608000xf32>
    %ws_conv_wrep_5120_s13 = memref.alloc() : memref<5120xf32>
    %s157 = memref.alloc() : memref<2304000xf32>
    %ws_bn_7680_a_s14 = memref.alloc() : memref<7680xf32>
    %ws_bn_7680_b_s14 = memref.alloc() : memref<7680xf32>
    %s160 = memref.alloc() : memref<16xf32>
    %s161 = memref.alloc() : memref<16xf32>
    %ws_bn_16_var_s14 = memref.alloc() : memref<16xf32>
    %s162 = memref.alloc() : memref<13824000xf32>
    %ws_bn_27648_a_s17 = memref.alloc() : memref<27648xf32>
    %ws_bn_27648_b_s17 = memref.alloc() : memref<27648xf32>
    %s165 = memref.alloc() : memref<96xf32>
    %s166 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s17 = memref.alloc() : memref<96xf32>
    %s164 = memref.alloc() : memref<13824000xf32>
    %s167 = memref.alloc() : memref<3456000xf32>
    %ws_bn_27648_a_s21 = memref.alloc() : memref<27648xf32>
    %ws_bn_27648_b_s21 = memref.alloc() : memref<27648xf32>
    %s170 = memref.alloc() : memref<96xf32>
    %s171 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s21 = memref.alloc() : memref<96xf32>
    %s172 = memref.alloc() : memref<864000xf32>
    %ws_bn_3840_a_s25 = memref.alloc() : memref<3840xf32>
    %ws_bn_3840_b_s25 = memref.alloc() : memref<3840xf32>
    %s175 = memref.alloc() : memref<24xf32>
    %s176 = memref.alloc() : memref<24xf32>
    %ws_bn_24_var_s25 = memref.alloc() : memref<24xf32>
    %s177 = memref.alloc() : memref<5184000xf32>
    %ws_bn_41472_a_s28 = memref.alloc() : memref<41472xf32>
    %ws_bn_41472_b_s28 = memref.alloc() : memref<41472xf32>
    %s180 = memref.alloc() : memref<144xf32>
    %s181 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s28 = memref.alloc() : memref<144xf32>
    %s179 = memref.alloc() : memref<5184000xf32>
    %s182 = memref.alloc() : memref<1296000xf32>
    %ws_bn_18000_a_s32 = memref.alloc() : memref<18000xf32>
    %ws_bn_18000_b_s32 = memref.alloc() : memref<18000xf32>
    %s185 = memref.alloc() : memref<144xf32>
    %s186 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s32 = memref.alloc() : memref<144xf32>
    %s187 = memref.alloc() : memref<360000xf32>
    %ws_bn_10000_a_s36 = memref.alloc() : memref<10000xf32>
    %ws_bn_10000_b_s36 = memref.alloc() : memref<10000xf32>
    %s190 = memref.alloc() : memref<40xf32>
    %s191 = memref.alloc() : memref<40xf32>
    %ws_bn_40_var_s36 = memref.alloc() : memref<40xf32>
    %s192 = memref.alloc() : memref<2160000xf32>
    %ws_bn_30000_a_s39 = memref.alloc() : memref<30000xf32>
    %ws_bn_30000_b_s39 = memref.alloc() : memref<30000xf32>
    %s195 = memref.alloc() : memref<240xf32>
    %s196 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s39 = memref.alloc() : memref<240xf32>
    %s194 = memref.alloc() : memref<2160000xf32>
    %s197 = memref.alloc() : memref<540000xf32>
    %ws_bn_12000_a_s43 = memref.alloc() : memref<12000xf32>
    %ws_bn_12000_b_s43 = memref.alloc() : memref<12000xf32>
    %s200 = memref.alloc() : memref<240xf32>
    %s201 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s43 = memref.alloc() : memref<240xf32>
    %s199 = memref.alloc() : memref<540000xf32>
    %s202 = memref.alloc() : memref<180000xf32>
    %ws_bn_4000_a_s47 = memref.alloc() : memref<4000xf32>
    %ws_bn_4000_b_s47 = memref.alloc() : memref<4000xf32>
    %s205 = memref.alloc() : memref<80xf32>
    %s206 = memref.alloc() : memref<80xf32>
    %ws_bn_80_var_s47 = memref.alloc() : memref<80xf32>
    %s204 = memref.alloc() : memref<180000xf32>
    %ws_conv_wrep_384000_s49 = memref.alloc() : memref<384000xf32>
    %s207 = memref.alloc() : memref<1080000xf32>
    %ws_bn_24000_a_s50 = memref.alloc() : memref<24000xf32>
    %ws_bn_24000_b_s50 = memref.alloc() : memref<24000xf32>
    %s210 = memref.alloc() : memref<480xf32>
    %s211 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s50 = memref.alloc() : memref<480xf32>
    %s209 = memref.alloc() : memref<1080000xf32>
    %s212 = memref.alloc() : memref<1080000xf32>
    %ws_bn_24000_a_s54 = memref.alloc() : memref<24000xf32>
    %ws_bn_24000_b_s54 = memref.alloc() : memref<24000xf32>
    %s215 = memref.alloc() : memref<480xf32>
    %s216 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s54 = memref.alloc() : memref<480xf32>
    %s214 = memref.alloc() : memref<1080000xf32>
    %s217 = memref.alloc() : memref<252000xf32>
    %ws_bn_5600_a_s58 = memref.alloc() : memref<5600xf32>
    %ws_bn_5600_b_s58 = memref.alloc() : memref<5600xf32>
    %s220 = memref.alloc() : memref<112xf32>
    %s221 = memref.alloc() : memref<112xf32>
    %ws_bn_112_var_s58 = memref.alloc() : memref<112xf32>
    %s222 = memref.alloc() : memref<1512000xf32>
    %ws_bn_33600_a_s61 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s61 = memref.alloc() : memref<33600xf32>
    %s225 = memref.alloc() : memref<672xf32>
    %s226 = memref.alloc() : memref<672xf32>
    %ws_bn_672_var_s61 = memref.alloc() : memref<672xf32>
    %s224 = memref.alloc() : memref<1512000xf32>
    %s227 = memref.alloc() : memref<430080xf32>
    %ws_bn_21504_a_s65 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s65 = memref.alloc() : memref<21504xf32>
    %s230 = memref.alloc() : memref<672xf32>
    %s231 = memref.alloc() : memref<672xf32>
    %ws_bn_672_var_s65 = memref.alloc() : memref<672xf32>
    %s229 = memref.alloc() : memref<430080xf32>
    %ws_conv_col_430080_s68 = memref.alloc() : memref<430080xf32>
    %ws_conv_part_491520_s68 = memref.alloc() : memref<491520xf32>
    %s232 = memref.alloc() : memref<122880xf32>
    %ws_bn_6144_a_s69 = memref.alloc() : memref<6144xf32>
    %ws_bn_6144_b_s69 = memref.alloc() : memref<6144xf32>
    %s235 = memref.alloc() : memref<192xf32>
    %s236 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s69 = memref.alloc() : memref<192xf32>
    %s234 = memref.alloc() : memref<122880xf32>
    %s237 = memref.alloc() : memref<737280xf32>
    %ws_bn_36864_a_s72 = memref.alloc() : memref<36864xf32>
    %ws_bn_36864_b_s72 = memref.alloc() : memref<36864xf32>
    %s240 = memref.alloc() : memref<1152xf32>
    %s241 = memref.alloc() : memref<1152xf32>
    %ws_bn_1152_var_s72 = memref.alloc() : memref<1152xf32>
    %s239 = memref.alloc() : memref<737280xf32>
    %s242 = memref.alloc() : memref<737280xf32>
    %ws_bn_36864_a_s76 = memref.alloc() : memref<36864xf32>
    %ws_bn_36864_b_s76 = memref.alloc() : memref<36864xf32>
    %s245 = memref.alloc() : memref<1152xf32>
    %s246 = memref.alloc() : memref<1152xf32>
    %ws_bn_1152_var_s76 = memref.alloc() : memref<1152xf32>
    %s244 = memref.alloc() : memref<737280xf32>
    %ws_conv_part_819200_s79 = memref.alloc() : memref<819200xf32>
    %s247 = memref.alloc() : memref<204800xf32>
    %ws_bn_10240_a_s80 = memref.alloc() : memref<10240xf32>
    %ws_bn_10240_b_s80 = memref.alloc() : memref<10240xf32>
    %s250 = memref.alloc() : memref<320xf32>
    %s251 = memref.alloc() : memref<320xf32>
    %ws_bn_320_var_s80 = memref.alloc() : memref<320xf32>
    %s249 = memref.alloc() : memref<204800xf32>
    %ws_conv_part_819200_s82 = memref.alloc() : memref<819200xf32>
    %s252 = memref.alloc() : memref<819200xf32>
    %ws_bn_40960_a_s83 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s83 = memref.alloc() : memref<40960xf32>
    %s255 = memref.alloc() : memref<1280xf32>
    %s256 = memref.alloc() : memref<1280xf32>
    %ws_bn_1280_var_s83 = memref.alloc() : memref<1280xf32>
    %s257 = memref.alloc() : memref<819200xf32>
    %s258 = memref.alloc() : memref<12800xf32>
    func.call @conv_im2col(%s140, %ws_conv_col_3888000_s0, %c3888000) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<1728000xf32>, memref<3888000xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_3888000_s0, %s0, %ws_conv_part_4608000_s0, %c144000, %c32, %c27) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<3888000xf32>, memref<864xf32>, memref<4608000xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_4608000_s0, %s141, %c4608000) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<4608000xf32>, memref<4608000xf32>, index) -> ()
    func.call @tensor_op(%s73, %s76, %s79, %s82, %s85, %s88, %s91, %s94, %s97, %s100, %s103, %s106, %s109, %s112, %s115, %s118, %s121, %s124, %s127, %s130, %s133, %s136, %s139, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s141, %ws_bn_15360_a_s2, %ws_bn_15360_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s141, %ws_bn_15360_a_s2, %ws_bn_15360_b_s2, %s144, %s145, %ws_bn_32_var_s2, %s71, %s72, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s141, %s144, %s145, %s1, %s2, %s146, %c4608000) {kcert.stage = "s3_archived_bn_apply"} : (memref<4608000xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4608000xf32>, index) -> ()
    func.call @conv2d(%s146, %s3, %s147, %c320) {kcert.stage = "s5_archived_conv_tf32"} : (memref<4608000xf32>, memref<1024xf32>, memref<4608000xf32>, index) -> ()
    func.call @bn_partials_shifted(%s147, %ws_bn_15360_a_s6, %ws_bn_15360_b_s6, %c32) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s147, %ws_bn_15360_a_s6, %ws_bn_15360_b_s6, %s150, %s151, %ws_bn_32_var_s6, %s74, %s75, %c32) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_0(%s147, %s150, %s151, %s4, %s5, %s149, %c4608000) {kcert.stage = "s7_archived_bn_apply"} : (memref<4608000xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4608000xf32>, index) -> ()
    func.call @conv_folds(%s149, %s6, %s152, %c320) {kcert.stage = "s9_archived_conv_folds"} : (memref<4608000xf32>, memref<288xf32>, memref<4608000xf32>, index) -> ()
    func.call @bn_partials_shifted(%s152, %ws_bn_15360_a_s10, %ws_bn_15360_b_s10, %c32) {kcert.stage = "s10_archived_bn_stats_0"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s152, %ws_bn_15360_a_s10, %ws_bn_15360_b_s10, %s155, %s156, %ws_bn_32_var_s10, %s77, %s78, %c32) {kcert.stage = "s10_archived_bn_stats_1"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_0(%s152, %s155, %s156, %s7, %s8, %s154, %c4608000) {kcert.stage = "s11_archived_bn_apply"} : (memref<4608000xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4608000xf32>, index) -> ()
    func.call @conv_weight_replicate(%s9, %ws_conv_wrep_5120_s13, %c5120) {kcert.stage = "s13_archived_conv_grouped_gemm_0"} : (memref<512xf32>, memref<5120xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_5120_s13, %s154, %s157, %c160, %c14400, %c32) {kcert.stage = "s13_archived_conv_grouped_gemm_1"} : (memref<5120xf32>, memref<4608000xf32>, memref<2304000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s157, %ws_bn_7680_a_s14, %ws_bn_7680_b_s14, %c16) {kcert.stage = "s14_archived_bn_stats_0"} : (memref<2304000xf32>, memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s157, %ws_bn_7680_a_s14, %ws_bn_7680_b_s14, %s160, %s161, %ws_bn_16_var_s14, %s80, %s81, %c16) {kcert.stage = "s14_archived_bn_stats_1"} : (memref<2304000xf32>, memref<7680xf32>, memref<7680xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @bn_apply_1(%s157, %s160, %s161, %s10, %s11, %s159, %c2304000) {kcert.stage = "s15_archived_bn_apply"} : (memref<2304000xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<2304000xf32>, index) -> ()
    func.call @conv2d_0(%s159, %s12, %s162, %c960) {kcert.stage = "s16_archived_conv_tf32"} : (memref<2304000xf32>, memref<1536xf32>, memref<13824000xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s162, %ws_bn_27648_a_s17, %ws_bn_27648_b_s17, %c96) {kcert.stage = "s17_archived_bn_stats_0"} : (memref<13824000xf32>, memref<27648xf32>, memref<27648xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s162, %ws_bn_27648_a_s17, %ws_bn_27648_b_s17, %s165, %s166, %ws_bn_96_var_s17, %s83, %s84, %c96) {kcert.stage = "s17_archived_bn_stats_1"} : (memref<13824000xf32>, memref<27648xf32>, memref<27648xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_2(%s162, %s165, %s166, %s13, %s14, %s164, %c13824000) {kcert.stage = "s18_archived_bn_apply"} : (memref<13824000xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<13824000xf32>, index) -> ()
    func.call @conv_folds_0(%s164, %s15, %s167, %c960) {kcert.stage = "s20_archived_conv_folds"} : (memref<13824000xf32>, memref<864xf32>, memref<3456000xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s167, %ws_bn_27648_a_s21, %ws_bn_27648_b_s21, %c96) {kcert.stage = "s21_archived_bn_stats_0"} : (memref<3456000xf32>, memref<27648xf32>, memref<27648xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s167, %ws_bn_27648_a_s21, %ws_bn_27648_b_s21, %s170, %s171, %ws_bn_96_var_s21, %s86, %s87, %c96) {kcert.stage = "s21_archived_bn_stats_1"} : (memref<3456000xf32>, memref<27648xf32>, memref<27648xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_3(%s167, %s170, %s171, %s16, %s17, %s169, %c3456000) {kcert.stage = "s22_archived_bn_apply"} : (memref<3456000xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<3456000xf32>, index) -> ()
    func.call @conv2d_1(%s169, %s18, %s172, %c240) {kcert.stage = "s24_archived_conv_tf32"} : (memref<3456000xf32>, memref<2304xf32>, memref<864000xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s172, %ws_bn_3840_a_s25, %ws_bn_3840_b_s25, %c24) {kcert.stage = "s25_archived_bn_stats_0"} : (memref<864000xf32>, memref<3840xf32>, memref<3840xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s172, %ws_bn_3840_a_s25, %ws_bn_3840_b_s25, %s175, %s176, %ws_bn_24_var_s25, %s89, %s90, %c24) {kcert.stage = "s25_archived_bn_stats_1"} : (memref<864000xf32>, memref<3840xf32>, memref<3840xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply_4(%s172, %s175, %s176, %s19, %s20, %s174, %c864000) {kcert.stage = "s26_archived_bn_apply"} : (memref<864000xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<864000xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s21, %s174, %s177, %c1440, %c3600, %c24) {kcert.stage = "s27_archived_conv_1x1_tf32"} : (memref<3456xf32>, memref<864000xf32>, memref<5184000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s177, %ws_bn_41472_a_s28, %ws_bn_41472_b_s28, %c144) {kcert.stage = "s28_archived_bn_stats_0"} : (memref<5184000xf32>, memref<41472xf32>, memref<41472xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s177, %ws_bn_41472_a_s28, %ws_bn_41472_b_s28, %s180, %s181, %ws_bn_144_var_s28, %s92, %s93, %c144) {kcert.stage = "s28_archived_bn_stats_1"} : (memref<5184000xf32>, memref<41472xf32>, memref<41472xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_5(%s177, %s180, %s181, %s22, %s23, %s179, %c5184000) {kcert.stage = "s29_archived_bn_apply"} : (memref<5184000xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<5184000xf32>, index) -> ()
    func.call @conv_folds_1(%s179, %s24, %s182, %c1440) {kcert.stage = "s31_archived_conv_folds"} : (memref<5184000xf32>, memref<1296xf32>, memref<1296000xf32>, index) -> ()
    func.call @bn_partials_shifted_5(%s182, %ws_bn_18000_a_s32, %ws_bn_18000_b_s32, %c144) {kcert.stage = "s32_archived_bn_stats_0"} : (memref<1296000xf32>, memref<18000xf32>, memref<18000xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s182, %ws_bn_18000_a_s32, %ws_bn_18000_b_s32, %s185, %s186, %ws_bn_144_var_s32, %s95, %s96, %c144) {kcert.stage = "s32_archived_bn_stats_1"} : (memref<1296000xf32>, memref<18000xf32>, memref<18000xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_6(%s182, %s185, %s186, %s25, %s26, %s184, %c1296000) {kcert.stage = "s33_archived_bn_apply"} : (memref<1296000xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<1296000xf32>, index) -> ()
    func.call @conv2d_2(%s184, %s27, %s187, %c400) {kcert.stage = "s35_archived_conv_tf32"} : (memref<1296000xf32>, memref<5760xf32>, memref<360000xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s187, %ws_bn_10000_a_s36, %ws_bn_10000_b_s36, %c40) {kcert.stage = "s36_archived_bn_stats_0"} : (memref<360000xf32>, memref<10000xf32>, memref<10000xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s187, %ws_bn_10000_a_s36, %ws_bn_10000_b_s36, %s190, %s191, %ws_bn_40_var_s36, %s98, %s99, %c40) {kcert.stage = "s36_archived_bn_stats_1"} : (memref<360000xf32>, memref<10000xf32>, memref<10000xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, index) -> ()
    func.call @bn_apply_7(%s187, %s190, %s191, %s28, %s29, %s189, %c360000) {kcert.stage = "s37_archived_bn_apply"} : (memref<360000xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<360000xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%s30, %s189, %s192, %c2400, %c900, %c40) {kcert.stage = "s38_archived_conv_1x1_tf32"} : (memref<9600xf32>, memref<360000xf32>, memref<2160000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s192, %ws_bn_30000_a_s39, %ws_bn_30000_b_s39, %c240) {kcert.stage = "s39_archived_bn_stats_0"} : (memref<2160000xf32>, memref<30000xf32>, memref<30000xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s192, %ws_bn_30000_a_s39, %ws_bn_30000_b_s39, %s195, %s196, %ws_bn_240_var_s39, %s101, %s102, %c240) {kcert.stage = "s39_archived_bn_stats_1"} : (memref<2160000xf32>, memref<30000xf32>, memref<30000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_8(%s192, %s195, %s196, %s31, %s32, %s194, %c2160000) {kcert.stage = "s40_archived_bn_apply"} : (memref<2160000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<2160000xf32>, index) -> ()
    func.call @conv_folds_2(%s194, %s33, %s197, %c2400) {kcert.stage = "s42_archived_conv_folds"} : (memref<2160000xf32>, memref<2160xf32>, memref<540000xf32>, index) -> ()
    func.call @bn_partials_shifted_8(%s197, %ws_bn_12000_a_s43, %ws_bn_12000_b_s43, %c240) {kcert.stage = "s43_archived_bn_stats_0"} : (memref<540000xf32>, memref<12000xf32>, memref<12000xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s197, %ws_bn_12000_a_s43, %ws_bn_12000_b_s43, %s200, %s201, %ws_bn_240_var_s43, %s104, %s105, %c240) {kcert.stage = "s43_archived_bn_stats_1"} : (memref<540000xf32>, memref<12000xf32>, memref<12000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_9(%s197, %s200, %s201, %s34, %s35, %s199, %c540000) {kcert.stage = "s44_archived_bn_apply"} : (memref<540000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<540000xf32>, index) -> ()
    func.call @conv2d_3(%s199, %s36, %s202, %c800) {kcert.stage = "s46_archived_conv_direct"} : (memref<540000xf32>, memref<19200xf32>, memref<180000xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s202, %ws_bn_4000_a_s47, %ws_bn_4000_b_s47, %c80) {kcert.stage = "s47_archived_bn_stats_0"} : (memref<180000xf32>, memref<4000xf32>, memref<4000xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s202, %ws_bn_4000_a_s47, %ws_bn_4000_b_s47, %s205, %s206, %ws_bn_80_var_s47, %s107, %s108, %c80) {kcert.stage = "s47_archived_bn_stats_1"} : (memref<180000xf32>, memref<4000xf32>, memref<4000xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, index) -> ()
    func.call @bn_apply_10(%s202, %s205, %s206, %s37, %s38, %s204, %c180000) {kcert.stage = "s48_archived_bn_apply"} : (memref<180000xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<180000xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s39, %ws_conv_wrep_384000_s49, %c384000) {kcert.stage = "s49_archived_conv_grouped_gemm_0"} : (memref<38400xf32>, memref<384000xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_384000_s49, %s204, %s207, %c4800, %c225, %c80) {kcert.stage = "s49_archived_conv_grouped_gemm_1"} : (memref<384000xf32>, memref<180000xf32>, memref<1080000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_10(%s207, %ws_bn_24000_a_s50, %ws_bn_24000_b_s50, %c480) {kcert.stage = "s50_archived_bn_stats_0"} : (memref<1080000xf32>, memref<24000xf32>, memref<24000xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s207, %ws_bn_24000_a_s50, %ws_bn_24000_b_s50, %s210, %s211, %ws_bn_480_var_s50, %s110, %s111, %c480) {kcert.stage = "s50_archived_bn_stats_1"} : (memref<1080000xf32>, memref<24000xf32>, memref<24000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_11(%s207, %s210, %s211, %s40, %s41, %s209, %c1080000) {kcert.stage = "s51_archived_bn_apply"} : (memref<1080000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<1080000xf32>, index) -> ()
    func.call @conv_folds_3(%s209, %s42, %s212, %c4800) {kcert.stage = "s53_archived_conv_folds"} : (memref<1080000xf32>, memref<4320xf32>, memref<1080000xf32>, index) -> ()
    func.call @bn_partials_shifted_10(%s212, %ws_bn_24000_a_s54, %ws_bn_24000_b_s54, %c480) {kcert.stage = "s54_archived_bn_stats_0"} : (memref<1080000xf32>, memref<24000xf32>, memref<24000xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s212, %ws_bn_24000_a_s54, %ws_bn_24000_b_s54, %s215, %s216, %ws_bn_480_var_s54, %s113, %s114, %c480) {kcert.stage = "s54_archived_bn_stats_1"} : (memref<1080000xf32>, memref<24000xf32>, memref<24000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_11(%s212, %s215, %s216, %s43, %s44, %s214, %c1080000) {kcert.stage = "s55_archived_bn_apply"} : (memref<1080000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<1080000xf32>, index) -> ()
    func.call @conv2d_4(%s214, %s45, %s217, %c1120) {kcert.stage = "s57_archived_conv_direct"} : (memref<1080000xf32>, memref<53760xf32>, memref<252000xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s217, %ws_bn_5600_a_s58, %ws_bn_5600_b_s58, %c112) {kcert.stage = "s58_archived_bn_stats_0"} : (memref<252000xf32>, memref<5600xf32>, memref<5600xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s217, %ws_bn_5600_a_s58, %ws_bn_5600_b_s58, %s220, %s221, %ws_bn_112_var_s58, %s116, %s117, %c112) {kcert.stage = "s58_archived_bn_stats_1"} : (memref<252000xf32>, memref<5600xf32>, memref<5600xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, index) -> ()
    func.call @bn_apply_12(%s217, %s220, %s221, %s46, %s47, %s219, %c252000) {kcert.stage = "s59_archived_bn_apply"} : (memref<252000xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<252000xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s48, %s219, %s222, %c6720, %c225, %c112) {kcert.stage = "s60_archived_conv_1x1_tf32"} : (memref<75264xf32>, memref<252000xf32>, memref<1512000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_12(%s222, %ws_bn_33600_a_s61, %ws_bn_33600_b_s61, %c672) {kcert.stage = "s61_archived_bn_stats_0"} : (memref<1512000xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s222, %ws_bn_33600_a_s61, %ws_bn_33600_b_s61, %s225, %s226, %ws_bn_672_var_s61, %s119, %s120, %c672) {kcert.stage = "s61_archived_bn_stats_1"} : (memref<1512000xf32>, memref<33600xf32>, memref<33600xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_apply_13(%s222, %s225, %s226, %s49, %s50, %s224, %c1512000) {kcert.stage = "s62_archived_bn_apply"} : (memref<1512000xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<1512000xf32>, index) -> ()
    func.call @conv_folds_4(%s224, %s51, %s227, %c6720) {kcert.stage = "s64_archived_conv_folds"} : (memref<1512000xf32>, memref<6048xf32>, memref<430080xf32>, index) -> ()
    func.call @bn_partials_shifted_13(%s227, %ws_bn_21504_a_s65, %ws_bn_21504_b_s65, %c672) {kcert.stage = "s65_archived_bn_stats_0"} : (memref<430080xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_13(%s227, %ws_bn_21504_a_s65, %ws_bn_21504_b_s65, %s230, %s231, %ws_bn_672_var_s65, %s122, %s123, %c672) {kcert.stage = "s65_archived_bn_stats_1"} : (memref<430080xf32>, memref<21504xf32>, memref<21504xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_apply_14(%s227, %s230, %s231, %s52, %s53, %s229, %c430080) {kcert.stage = "s66_archived_bn_apply"} : (memref<430080xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<430080xf32>, index) -> ()
    func.call @conv_im2col_0(%s229, %ws_conv_col_430080_s68, %c430080) {kcert.stage = "s68_archived_conv_gemm_0"} : (memref<430080xf32>, memref<430080xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_430080_s68, %s54, %ws_conv_part_491520_s68, %c2560, %c192, %c168) {kcert.stage = "s68_archived_conv_gemm_1"} : (memref<430080xf32>, memref<129024xf32>, memref<491520xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_491520_s68, %s232, %c1920) {kcert.stage = "s68_archived_conv_gemm_2"} : (memref<491520xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_partials_shifted_14(%s232, %ws_bn_6144_a_s69, %ws_bn_6144_b_s69, %c192) {kcert.stage = "s69_archived_bn_stats_0"} : (memref<122880xf32>, memref<6144xf32>, memref<6144xf32>, index) -> ()
    func.call @bn_reduce_shifted_14(%s232, %ws_bn_6144_a_s69, %ws_bn_6144_b_s69, %s235, %s236, %ws_bn_192_var_s69, %s125, %s126, %c192) {kcert.stage = "s69_archived_bn_stats_1"} : (memref<122880xf32>, memref<6144xf32>, memref<6144xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_15(%s232, %s235, %s236, %s55, %s56, %s234, %c122880) {kcert.stage = "s70_archived_bn_apply"} : (memref<122880xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<122880xf32>, index) -> ()
    func.call @conv2d_5(%s234, %s57, %s237, %c11520) {kcert.stage = "s71_archived_conv_direct"} : (memref<122880xf32>, memref<221184xf32>, memref<737280xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s237, %ws_bn_36864_a_s72, %ws_bn_36864_b_s72, %c1152) {kcert.stage = "s72_archived_bn_stats_0"} : (memref<737280xf32>, memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s237, %ws_bn_36864_a_s72, %ws_bn_36864_b_s72, %s240, %s241, %ws_bn_1152_var_s72, %s128, %s129, %c1152) {kcert.stage = "s72_archived_bn_stats_1"} : (memref<737280xf32>, memref<36864xf32>, memref<36864xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_apply_16(%s237, %s240, %s241, %s58, %s59, %s239, %c737280) {kcert.stage = "s73_archived_bn_apply"} : (memref<737280xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<737280xf32>, index) -> ()
    func.call @conv_folds_5(%s239, %s60, %s242, %c11520) {kcert.stage = "s75_archived_conv_folds"} : (memref<737280xf32>, memref<10368xf32>, memref<737280xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s242, %ws_bn_36864_a_s76, %ws_bn_36864_b_s76, %c1152) {kcert.stage = "s76_archived_bn_stats_0"} : (memref<737280xf32>, memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s242, %ws_bn_36864_a_s76, %ws_bn_36864_b_s76, %s245, %s246, %ws_bn_1152_var_s76, %s131, %s132, %c1152) {kcert.stage = "s76_archived_bn_stats_1"} : (memref<737280xf32>, memref<36864xf32>, memref<36864xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_apply_16(%s242, %s245, %s246, %s61, %s62, %s244, %c737280) {kcert.stage = "s77_archived_bn_apply"} : (memref<737280xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<737280xf32>, index) -> ()
    func.call @conv_im2col_1(%s244, %ws_conv_col_737280_s79, %c737280) {kcert.stage = "s79_archived_conv_gemm_0"} : (memref<737280xf32>, memref<737280xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_737280_s79, %s63, %ws_conv_part_819200_s79, %c2560, %c320, %c288) {kcert.stage = "s79_archived_conv_gemm_1"} : (memref<737280xf32>, memref<368640xf32>, memref<819200xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_819200_s79, %s247, %c3200) {kcert.stage = "s79_archived_conv_gemm_2"} : (memref<819200xf32>, memref<204800xf32>, index) -> ()
    func.call @bn_partials_shifted_16(%s247, %ws_bn_10240_a_s80, %ws_bn_10240_b_s80, %c320) {kcert.stage = "s80_archived_bn_stats_0"} : (memref<204800xf32>, memref<10240xf32>, memref<10240xf32>, index) -> ()
    func.call @bn_reduce_shifted_16(%s247, %ws_bn_10240_a_s80, %ws_bn_10240_b_s80, %s250, %s251, %ws_bn_320_var_s80, %s134, %s135, %c320) {kcert.stage = "s80_archived_bn_stats_1"} : (memref<204800xf32>, memref<10240xf32>, memref<10240xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, index) -> ()
    func.call @bn_apply_17(%s247, %s250, %s251, %s64, %s65, %s249, %c204800) {kcert.stage = "s81_archived_bn_apply"} : (memref<204800xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<204800xf32>, index) -> ()
    func.call @conv_im2col_2(%s249, %ws_conv_col_204800_s82, %c204800) {kcert.stage = "s82_archived_conv_gemm_0"} : (memref<204800xf32>, memref<204800xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_col_204800_s82, %s66, %ws_conv_part_819200_s82, %c640, %c1280, %c320) {kcert.stage = "s82_archived_conv_gemm_1"} : (memref<204800xf32>, memref<409600xf32>, memref<819200xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_819200_s82, %s252, %c819200) {kcert.stage = "s82_archived_conv_gemm_2"} : (memref<819200xf32>, memref<819200xf32>, index) -> ()
    func.call @bn_partials_shifted_17(%s252, %ws_bn_40960_a_s83, %ws_bn_40960_b_s83, %c1280) {kcert.stage = "s83_archived_bn_stats_0"} : (memref<819200xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_17(%s252, %ws_bn_40960_a_s83, %ws_bn_40960_b_s83, %s255, %s256, %ws_bn_1280_var_s83, %s137, %s138, %c1280) {kcert.stage = "s83_archived_bn_stats_1"} : (memref<819200xf32>, memref<40960xf32>, memref<40960xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, index) -> ()
    func.call @bn_apply_18(%s252, %s255, %s256, %s67, %s68, %s257, %c819200) {kcert.stage = "s84_archived_bn_apply"} : (memref<819200xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<819200xf32>, index) -> ()
    func.call @pool(%s257, %s258, %c10) {kcert.stage = "s86_archived_pool"} : (memref<819200xf32>, memref<12800xf32>, index) -> ()
    func.call @l3_addmm(%s258, %s69, %s259, %s70, %c10, %c1000, %c1280) {kcert.stage = "s87_archived_gemm_tiles"} : (memref<12800xf32>, memref<1280000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<1728000xf32>, %output: memref<3888000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14400 = arith.constant 14400 : index
    %c27 = arith.constant 27 : index
    %c120 = arith.constant 120 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c241 = arith.constant 241 : index
    %c239 = arith.constant 239 : index
    %c240 = arith.constant 240 : index
    %c172800 = arith.constant 172800 : index
    %c57600 = arith.constant 57600 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c27 : index
      %bp = arith.divui %i, %c27 : index
      %b = arith.divui %bp, %c14400 : index
      %p = arith.remui %bp, %c14400 : index
      %oh = arith.divui %p, %c120 : index
      %ow = arith.remui %p, %c120 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c241 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c239 : index
      %ic_h = arith.remui %sh_h, %c240 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c241 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c239 : index
      %ic_w = arith.remui %sh_w, %c240 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c172800 : index
      %chan = arith.muli %icl, %c57600 : index
      %rowo = arith.muli %ic_h, %c240 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<1728000xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<3888000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<3888000xf32>, %b: memref<864xf32>, %c: memref<4608000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 27 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 27 : index
    %rb = arith.constant 144000 : index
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
          %av = memref.load %a[%a_index] : memref<3888000xf32>
          %bv = memref.load %b[%b_index] : memref<864xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4608000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<4608000xf32>, %out: memref<4608000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14400 = arith.constant 14400 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c14400 : index
      %r = arith.divui %i, %c14400 : index
      %channel = arith.remui %r, %c32 : index
      %b = arith.divui %r, %c32 : index
      %bp0 = arith.muli %b, %c14400 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c32 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<4608000xf32>
      memref.store %v, %out[%i] : memref<4608000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %buf18: memref<1xi64>, %buf19: memref<1xi64>, %buf20: memref<1xi64>, %buf21: memref<1xi64>, %buf22: memref<1xi64>, %count: index) {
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
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<4608000xf32>, %partial: memref<15360xf32>, %partial2: memref<15360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %chw = arith.constant 460800 : index
    %chunk = arith.constant 300 : index
    %chunks = arith.constant 480 : index
    %per_plane = arith.constant 48 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<4608000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<4608000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<15360xf32>
        memref.store %t2, %partial2[%out_index] : memref<15360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<4608000xf32>, %partial: memref<15360xf32>, %partial2: memref<15360xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %running_mean: memref<32xf32>, %running_var: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 480 : index
    %hw = arith.constant 14400 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x480CA000 : f32
    %fdegrees = arith.constant 0x480C9FC0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<4608000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<15360xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<15360xf32>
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

  func.func @bn_apply(%x: memref<4608000xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<4608000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 32 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<4608000xf32>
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
      memref.store %tail0, %y[%i] : memref<4608000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<4608000xf32>, %weight: memref<1024xf32>, %output: memref<4608000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 14400 : index
    %batch_stride = arith.constant 460800 : index
    %out_length = arith.constant 14400 : index
    %terms = arith.constant 32 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 120 : index
    %stride_h = arith.constant 120 : index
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
          %x = memref.load %input[%address] : memref<4608000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1024xf32>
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
        memref.store %sum, %output[%out_index] : memref<4608000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_0(%x: memref<4608000xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<4608000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 32 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<4608000xf32>
      %mean = memref.load %save_mean[%channel] : memref<32xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<32xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<32xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<32xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<4608000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds(%input: memref<4608000xf32>, %weight: memref<288xf32>, %output: memref<4608000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c1 = arith.constant 1 : index
    %c460800 = arith.constant 460800 : index
    %c14400 = arith.constant 14400 : index
    %c9 = arith.constant 9 : index
    %c120 = arith.constant 120 : index
    %c3 = arith.constant 3 : index
    %c121 = arith.constant 121 : index
    %c119 = arith.constant 119 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c32 : index
      %channel = arith.remui %r, %c32 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c460800 : index
      %gbase = arith.muli %group, %c14400 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c14400 : index
      scf.for %p = %zero to %c14400 step %one {
        %oh = arith.divui %p, %c120 : index
        %ow = arith.remui %p, %c120 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c121 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c119 : index
          %ic_h = arith.remui %sh_h, %c120 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c121 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c119 : index
          %ic_w = arith.remui %sh_w, %c120 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c14400 : index
          %rowo = arith.muli %ic_h, %c120 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<4608000xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<288xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<4608000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate(%input: memref<512xf32>, %output: memref<5120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c512 : index
      %v = memref.load %input[%src] : memref<512xf32>
      memref.store %v, %output[%i] : memref<5120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<5120xf32>, %b: memref<4608000xf32>, %c: memref<2304000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 14400 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 460800 : index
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
          %av = memref.load %a[%a_index] : memref<5120xf32>
          %bv = memref.load %b[%b_index] : memref<4608000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2304000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<2304000xf32>, %partial: memref<7680xf32>, %partial2: memref<7680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %chw = arith.constant 230400 : index
    %chunk = arith.constant 300 : index
    %chunks = arith.constant 480 : index
    %per_plane = arith.constant 48 : index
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
        %center = memref.load %x[%plane] : memref<2304000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<2304000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<7680xf32>
        memref.store %t2, %partial2[%out_index] : memref<7680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<2304000xf32>, %partial: memref<7680xf32>, %partial2: memref<7680xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %variance: memref<16xf32>, %running_mean: memref<16xf32>, %running_var: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 480 : index
    %hw = arith.constant 14400 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x480CA000 : f32
    %fdegrees = arith.constant 0x480C9FC0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<2304000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<7680xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<7680xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<16xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<16xf32>
        memref.store %var, %variance[%slot_index] : memref<16xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<16xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<16xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<16xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<16xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_1(%x: memref<2304000xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %weight: memref<16xf32>, %bias: memref<16xf32>, %y: memref<2304000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2304000xf32>
      %mean = memref.load %save_mean[%channel] : memref<16xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<16xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<16xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<16xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<2304000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<2304000xf32>, %weight: memref<1536xf32>, %output: memref<13824000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 14400 : index
    %batch_stride = arith.constant 230400 : index
    %out_length = arith.constant 14400 : index
    %terms = arith.constant 16 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 120 : index
    %stride_h = arith.constant 120 : index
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
          %x = memref.load %input[%address] : memref<2304000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1536xf32>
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
        memref.store %sum, %output[%out_index] : memref<13824000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<13824000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %chw = arith.constant 1382400 : index
    %chunk = arith.constant 500 : index
    %chunks = arith.constant 288 : index
    %per_plane = arith.constant 28 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<13824000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<13824000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<27648xf32>
        memref.store %t2, %partial2[%out_index] : memref<27648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<13824000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 288 : index
    %hw = arith.constant 14400 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x480CA000 : f32
    %fdegrees = arith.constant 0x480C9FC0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<13824000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<27648xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<27648xf32>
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
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<96xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<96xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<96xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<96xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_2(%x: memref<13824000xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<13824000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<13824000xf32>
      %mean = memref.load %save_mean[%channel] : memref<96xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<96xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<96xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<96xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<13824000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_0(%input: memref<13824000xf32>, %weight: memref<864xf32>, %output: memref<3456000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %c1382400 = arith.constant 1382400 : index
    %c14400 = arith.constant 14400 : index
    %c9 = arith.constant 9 : index
    %c3600 = arith.constant 3600 : index
    %c60 = arith.constant 60 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c121 = arith.constant 121 : index
    %c119 = arith.constant 119 : index
    %c120 = arith.constant 120 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c96 : index
      %channel = arith.remui %r, %c96 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c1382400 : index
      %gbase = arith.muli %group, %c14400 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c3600 : index
      scf.for %p = %zero to %c3600 step %one {
        %oh = arith.divui %p, %c60 : index
        %ow = arith.remui %p, %c60 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c121 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c119 : index
          %ic_h = arith.remui %sh_h, %c120 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c121 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c119 : index
          %ic_w = arith.remui %sh_w, %c120 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c14400 : index
          %rowo = arith.muli %ic_h, %c120 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<13824000xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<864xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<3456000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<3456000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %chw = arith.constant 345600 : index
    %chunk = arith.constant 125 : index
    %chunks = arith.constant 288 : index
    %per_plane = arith.constant 28 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<3456000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<3456000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<27648xf32>
        memref.store %t2, %partial2[%out_index] : memref<27648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<3456000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 288 : index
    %hw = arith.constant 3600 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x470CA000 : f32
    %fdegrees = arith.constant 0x470C9F00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<3456000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<27648xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<27648xf32>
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
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<96xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<96xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<96xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<96xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_3(%x: memref<3456000xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<3456000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<3456000xf32>
      %mean = memref.load %save_mean[%channel] : memref<96xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<96xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<96xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<96xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<3456000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<3456000xf32>, %weight: memref<2304xf32>, %output: memref<864000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 24 : index
    %plane = arith.constant 3600 : index
    %batch_stride = arith.constant 345600 : index
    %out_length = arith.constant 3600 : index
    %terms = arith.constant 96 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 60 : index
    %stride_h = arith.constant 60 : index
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
          %x = memref.load %input[%address] : memref<3456000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2304xf32>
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
        memref.store %sum, %output[%out_index] : memref<864000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<864000xf32>, %partial: memref<3840xf32>, %partial2: memref<3840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %chw = arith.constant 86400 : index
    %chunk = arith.constant 225 : index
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
        %center = memref.load %x[%plane] : memref<864000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<864000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<3840xf32>
        memref.store %t2, %partial2[%out_index] : memref<3840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<864000xf32>, %partial: memref<3840xf32>, %partial2: memref<3840xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %variance: memref<24xf32>, %running_mean: memref<24xf32>, %running_var: memref<24xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 3600 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x470CA000 : f32
    %fdegrees = arith.constant 0x470C9F00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<864000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<3840xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<3840xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<24xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<24xf32>
        memref.store %var, %variance[%slot_index] : memref<24xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<24xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<24xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<24xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<24xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_4(%x: memref<864000xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %y: memref<864000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 24 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<864000xf32>
      %mean = memref.load %save_mean[%channel] : memref<24xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<24xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<24xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<24xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<864000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched(%a: memref<3456xf32>, %b: memref<864000xf32>, %c: memref<5184000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 24 : index
    %n = arith.constant 3600 : index
    %rb = arith.constant 144 : index
    %sb = arith.constant 86400 : index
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
          %av = memref.load %a[%a_index] : memref<3456xf32>
          %bv = memref.load %b[%b_index] : memref<864000xf32>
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
        memref.store %dot, %c[%c_index] : memref<5184000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<5184000xf32>, %partial: memref<41472xf32>, %partial2: memref<41472xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %chw = arith.constant 518400 : index
    %chunk = arith.constant 125 : index
    %chunks = arith.constant 288 : index
    %per_plane = arith.constant 28 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<5184000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<5184000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<41472xf32>
        memref.store %t2, %partial2[%out_index] : memref<41472xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<5184000xf32>, %partial: memref<41472xf32>, %partial2: memref<41472xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %running_mean: memref<144xf32>, %running_var: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 288 : index
    %hw = arith.constant 3600 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x470CA000 : f32
    %fdegrees = arith.constant 0x470C9F00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<5184000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<41472xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<41472xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<144xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<144xf32>
        memref.store %var, %variance[%slot_index] : memref<144xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<144xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<144xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<144xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_5(%x: memref<5184000xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<5184000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<5184000xf32>
      %mean = memref.load %save_mean[%channel] : memref<144xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<144xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<144xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<144xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<5184000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_1(%input: memref<5184000xf32>, %weight: memref<1296xf32>, %output: memref<1296000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %c1 = arith.constant 1 : index
    %c518400 = arith.constant 518400 : index
    %c3600 = arith.constant 3600 : index
    %c9 = arith.constant 9 : index
    %c900 = arith.constant 900 : index
    %c30 = arith.constant 30 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c61 = arith.constant 61 : index
    %c59 = arith.constant 59 : index
    %c60 = arith.constant 60 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c144 : index
      %channel = arith.remui %r, %c144 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c518400 : index
      %gbase = arith.muli %group, %c3600 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c900 : index
      scf.for %p = %zero to %c900 step %one {
        %oh = arith.divui %p, %c30 : index
        %ow = arith.remui %p, %c30 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c61 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c59 : index
          %ic_h = arith.remui %sh_h, %c60 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c61 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c59 : index
          %ic_w = arith.remui %sh_w, %c60 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c3600 : index
          %rowo = arith.muli %ic_h, %c60 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<5184000xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1296xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1296000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_5(%x: memref<1296000xf32>, %partial: memref<18000xf32>, %partial2: memref<18000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %chw = arith.constant 129600 : index
    %chunk = arith.constant 72 : index
    %chunks = arith.constant 125 : index
    %per_plane = arith.constant 12 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1296000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1296000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<18000xf32>
        memref.store %t2, %partial2[%out_index] : memref<18000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_5(%x: memref<1296000xf32>, %partial: memref<18000xf32>, %partial2: memref<18000xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %running_mean: memref<144xf32>, %running_var: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 125 : index
    %hw = arith.constant 900 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x460CA000 : f32
    %fdegrees = arith.constant 0x460C9C00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<1296000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<18000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<18000xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<144xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<144xf32>
        memref.store %var, %variance[%slot_index] : memref<144xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<144xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<144xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<144xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_6(%x: memref<1296000xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<1296000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1296000xf32>
      %mean = memref.load %save_mean[%channel] : memref<144xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<144xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<144xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<144xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<1296000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<1296000xf32>, %weight: memref<5760xf32>, %output: memref<360000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 40 : index
    %plane = arith.constant 900 : index
    %batch_stride = arith.constant 129600 : index
    %out_length = arith.constant 900 : index
    %terms = arith.constant 144 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 30 : index
    %stride_h = arith.constant 30 : index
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
          %x = memref.load %input[%address] : memref<1296000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<5760xf32>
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
        memref.store %sum, %output[%out_index] : memref<360000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_6(%x: memref<360000xf32>, %partial: memref<10000xf32>, %partial2: memref<10000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %chw = arith.constant 36000 : index
    %chunk = arith.constant 36 : index
    %chunks = arith.constant 250 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<360000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<360000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<10000xf32>
        memref.store %t2, %partial2[%out_index] : memref<10000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_6(%x: memref<360000xf32>, %partial: memref<10000xf32>, %partial2: memref<10000xf32>, %save_mean: memref<40xf32>, %save_invstd: memref<40xf32>, %variance: memref<40xf32>, %running_mean: memref<40xf32>, %running_var: memref<40xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 250 : index
    %hw = arith.constant 900 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x460CA000 : f32
    %fdegrees = arith.constant 0x460C9C00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<360000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<10000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<10000xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<40xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<40xf32>
        memref.store %var, %variance[%slot_index] : memref<40xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<40xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<40xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<40xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<40xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_7(%x: memref<360000xf32>, %save_mean: memref<40xf32>, %save_invstd: memref<40xf32>, %weight: memref<40xf32>, %bias: memref<40xf32>, %y: memref<360000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 40 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<360000xf32>
      %mean = memref.load %save_mean[%channel] : memref<40xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<40xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<40xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<40xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<360000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched_0(%a: memref<9600xf32>, %b: memref<360000xf32>, %c: memref<2160000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 40 : index
    %n = arith.constant 900 : index
    %rb = arith.constant 240 : index
    %sb = arith.constant 36000 : index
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
          %av = memref.load %a[%a_index] : memref<9600xf32>
          %bv = memref.load %b[%b_index] : memref<360000xf32>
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
        memref.store %dot, %c[%c_index] : memref<2160000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_7(%x: memref<2160000xf32>, %partial: memref<30000xf32>, %partial2: memref<30000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %chw = arith.constant 216000 : index
    %chunk = arith.constant 72 : index
    %chunks = arith.constant 125 : index
    %per_plane = arith.constant 12 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<2160000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<2160000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<30000xf32>
        memref.store %t2, %partial2[%out_index] : memref<30000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_7(%x: memref<2160000xf32>, %partial: memref<30000xf32>, %partial2: memref<30000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %variance: memref<240xf32>, %running_mean: memref<240xf32>, %running_var: memref<240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 125 : index
    %hw = arith.constant 900 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x460CA000 : f32
    %fdegrees = arith.constant 0x460C9C00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<2160000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<30000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<30000xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<240xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<240xf32>
        memref.store %var, %variance[%slot_index] : memref<240xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<240xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<240xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<240xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_8(%x: memref<2160000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<2160000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 240 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2160000xf32>
      %mean = memref.load %save_mean[%channel] : memref<240xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<240xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<240xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<240xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<2160000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_2(%input: memref<2160000xf32>, %weight: memref<2160xf32>, %output: memref<540000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c240 = arith.constant 240 : index
    %c1 = arith.constant 1 : index
    %c216000 = arith.constant 216000 : index
    %c900 = arith.constant 900 : index
    %c9 = arith.constant 9 : index
    %c225 = arith.constant 225 : index
    %c15 = arith.constant 15 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c31 = arith.constant 31 : index
    %c29 = arith.constant 29 : index
    %c30 = arith.constant 30 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c240 : index
      %channel = arith.remui %r, %c240 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c216000 : index
      %gbase = arith.muli %group, %c900 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c225 : index
      scf.for %p = %zero to %c225 step %one {
        %oh = arith.divui %p, %c15 : index
        %ow = arith.remui %p, %c15 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c31 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c29 : index
          %ic_h = arith.remui %sh_h, %c30 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c31 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c29 : index
          %ic_w = arith.remui %sh_w, %c30 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c900 : index
          %rowo = arith.muli %ic_h, %c30 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<2160000xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<2160xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<540000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_8(%x: memref<540000xf32>, %partial: memref<12000xf32>, %partial2: memref<12000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 54000 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<540000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<540000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<12000xf32>
        memref.store %t2, %partial2[%out_index] : memref<12000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_8(%x: memref<540000xf32>, %partial: memref<12000xf32>, %partial2: memref<12000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %variance: memref<240xf32>, %running_mean: memref<240xf32>, %running_var: memref<240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<540000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<12000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<12000xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<240xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<240xf32>
        memref.store %var, %variance[%slot_index] : memref<240xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<240xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<240xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<240xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_9(%x: memref<540000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<540000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 240 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<540000xf32>
      %mean = memref.load %save_mean[%channel] : memref<240xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<240xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<240xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<240xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<540000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<540000xf32>, %weight: memref<19200xf32>, %output: memref<180000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 80 : index
    %plane = arith.constant 225 : index
    %batch_stride = arith.constant 54000 : index
    %out_length = arith.constant 225 : index
    %terms = arith.constant 240 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 15 : index
    %stride_h = arith.constant 15 : index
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
          %x = memref.load %input[%address] : memref<540000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<19200xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<180000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_9(%x: memref<180000xf32>, %partial: memref<4000xf32>, %partial2: memref<4000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 18000 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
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
        %center = memref.load %x[%plane] : memref<180000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<180000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<4000xf32>
        memref.store %t2, %partial2[%out_index] : memref<4000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_9(%x: memref<180000xf32>, %partial: memref<4000xf32>, %partial2: memref<4000xf32>, %save_mean: memref<80xf32>, %save_invstd: memref<80xf32>, %variance: memref<80xf32>, %running_mean: memref<80xf32>, %running_var: memref<80xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<180000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<4000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<4000xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<80xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<80xf32>
        memref.store %var, %variance[%slot_index] : memref<80xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<80xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<80xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<80xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<80xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_10(%x: memref<180000xf32>, %save_mean: memref<80xf32>, %save_invstd: memref<80xf32>, %weight: memref<80xf32>, %bias: memref<80xf32>, %y: memref<180000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 80 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<180000xf32>
      %mean = memref.load %save_mean[%channel] : memref<80xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<80xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<80xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<80xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<180000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_0(%input: memref<38400xf32>, %output: memref<384000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c38400 = arith.constant 38400 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c38400 : index
      %v = memref.load %input[%src] : memref<38400xf32>
      memref.store %v, %output[%i] : memref<384000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<384000xf32>, %b: memref<180000xf32>, %c: memref<1080000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 80 : index
    %n = arith.constant 225 : index
    %rb = arith.constant 480 : index
    %sb = arith.constant 18000 : index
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
          %av = memref.load %a[%a_index] : memref<384000xf32>
          %bv = memref.load %b[%b_index] : memref<180000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1080000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_10(%x: memref<1080000xf32>, %partial: memref<24000xf32>, %partial2: memref<24000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 108000 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1080000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1080000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<24000xf32>
        memref.store %t2, %partial2[%out_index] : memref<24000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_10(%x: memref<1080000xf32>, %partial: memref<24000xf32>, %partial2: memref<24000xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %variance: memref<480xf32>, %running_mean: memref<480xf32>, %running_var: memref<480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<1080000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<24000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<24000xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<480xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<480xf32>
        memref.store %var, %variance[%slot_index] : memref<480xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<480xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<480xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<480xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_11(%x: memref<1080000xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<1080000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 480 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1080000xf32>
      %mean = memref.load %save_mean[%channel] : memref<480xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<480xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<480xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<480xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<1080000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_3(%input: memref<1080000xf32>, %weight: memref<4320xf32>, %output: memref<1080000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %c1 = arith.constant 1 : index
    %c108000 = arith.constant 108000 : index
    %c225 = arith.constant 225 : index
    %c9 = arith.constant 9 : index
    %c15 = arith.constant 15 : index
    %c3 = arith.constant 3 : index
    %c16 = arith.constant 16 : index
    %c14 = arith.constant 14 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c480 : index
      %channel = arith.remui %r, %c480 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c108000 : index
      %gbase = arith.muli %group, %c225 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c225 : index
      scf.for %p = %zero to %c225 step %one {
        %oh = arith.divui %p, %c15 : index
        %ow = arith.remui %p, %c15 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c16 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c14 : index
          %ic_h = arith.remui %sh_h, %c15 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c16 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c14 : index
          %ic_w = arith.remui %sh_w, %c15 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c225 : index
          %rowo = arith.muli %ic_h, %c15 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<1080000xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<4320xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1080000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_4(%input: memref<1080000xf32>, %weight: memref<53760xf32>, %output: memref<252000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 112 : index
    %plane = arith.constant 225 : index
    %batch_stride = arith.constant 108000 : index
    %out_length = arith.constant 225 : index
    %terms = arith.constant 480 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 15 : index
    %stride_h = arith.constant 15 : index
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
          %x = memref.load %input[%address] : memref<1080000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<53760xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<252000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_11(%x: memref<252000xf32>, %partial: memref<5600xf32>, %partial2: memref<5600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 25200 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<252000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<252000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<5600xf32>
        memref.store %t2, %partial2[%out_index] : memref<5600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_11(%x: memref<252000xf32>, %partial: memref<5600xf32>, %partial2: memref<5600xf32>, %save_mean: memref<112xf32>, %save_invstd: memref<112xf32>, %variance: memref<112xf32>, %running_mean: memref<112xf32>, %running_var: memref<112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<252000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<5600xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<5600xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<112xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<112xf32>
        memref.store %var, %variance[%slot_index] : memref<112xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<112xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<112xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<112xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_12(%x: memref<252000xf32>, %save_mean: memref<112xf32>, %save_invstd: memref<112xf32>, %weight: memref<112xf32>, %bias: memref<112xf32>, %y: memref<252000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 112 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<252000xf32>
      %mean = memref.load %save_mean[%channel] : memref<112xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<112xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<112xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<112xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<252000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched_1(%a: memref<75264xf32>, %b: memref<252000xf32>, %c: memref<1512000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 112 : index
    %n = arith.constant 225 : index
    %rb = arith.constant 672 : index
    %sb = arith.constant 25200 : index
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
          %av = memref.load %a[%a_index] : memref<75264xf32>
          %bv = memref.load %b[%b_index] : memref<252000xf32>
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
        memref.store %dot, %c[%c_index] : memref<1512000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_12(%x: memref<1512000xf32>, %partial: memref<33600xf32>, %partial2: memref<33600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 151200 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1512000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1512000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<33600xf32>
        memref.store %t2, %partial2[%out_index] : memref<33600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_12(%x: memref<1512000xf32>, %partial: memref<33600xf32>, %partial2: memref<33600xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %variance: memref<672xf32>, %running_mean: memref<672xf32>, %running_var: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<1512000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<33600xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<33600xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<672xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<672xf32>
        memref.store %var, %variance[%slot_index] : memref<672xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<672xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<672xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<672xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_13(%x: memref<1512000xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %weight: memref<672xf32>, %bias: memref<672xf32>, %y: memref<1512000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 672 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1512000xf32>
      %mean = memref.load %save_mean[%channel] : memref<672xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<672xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<672xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<672xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<1512000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_4(%input: memref<1512000xf32>, %weight: memref<6048xf32>, %output: memref<430080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c672 = arith.constant 672 : index
    %c1 = arith.constant 1 : index
    %c151200 = arith.constant 151200 : index
    %c225 = arith.constant 225 : index
    %c9 = arith.constant 9 : index
    %c64 = arith.constant 64 : index
    %c8 = arith.constant 8 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c14 = arith.constant 14 : index
    %c15 = arith.constant 15 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c672 : index
      %channel = arith.remui %r, %c672 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c151200 : index
      %gbase = arith.muli %group, %c225 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c64 : index
      scf.for %p = %zero to %c64 step %one {
        %oh = arith.divui %p, %c8 : index
        %ow = arith.remui %p, %c8 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c16 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c14 : index
          %ic_h = arith.remui %sh_h, %c15 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c16 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c14 : index
          %ic_w = arith.remui %sh_w, %c15 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c225 : index
          %rowo = arith.muli %ic_h, %c15 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<1512000xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<6048xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<430080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_13(%x: memref<430080xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 43008 : index
    %chunk = arith.constant 20 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<430080xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<430080xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<21504xf32>
        memref.store %t2, %partial2[%out_index] : memref<21504xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_13(%x: memref<430080xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %variance: memref<672xf32>, %running_mean: memref<672xf32>, %running_var: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
    %hw = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<430080xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<21504xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<21504xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<672xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<672xf32>
        memref.store %var, %variance[%slot_index] : memref<672xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<672xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<672xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<672xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_14(%x: memref<430080xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %weight: memref<672xf32>, %bias: memref<672xf32>, %y: memref<430080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 672 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<430080xf32>
      %mean = memref.load %save_mean[%channel] : memref<672xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<672xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<672xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<672xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<430080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_0(%input: memref<430080xf32>, %output: memref<430080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c672 = arith.constant 672 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c43008 = arith.constant 43008 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c672 : index
      %bp = arith.divui %i, %c672 : index
      %b = arith.divui %bp, %c64 : index
      %p = arith.remui %bp, %c64 : index
      %oh = arith.divui %p, %c8 : index
      %ow = arith.remui %p, %c8 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c43008 : index
      %chan = arith.muli %icl, %c64 : index
      %rowo = arith.muli %pc_h, %c8 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<430080xf32>
      memref.store %xl, %output[%i] : memref<430080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<430080xf32>, %b: memref<129024xf32>, %c: memref<491520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 672 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 672 : index
    %rb = arith.constant 640 : index
    %sb = arith.constant 168 : index
    %sa = arith.constant 168 : index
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
          %av = memref.load %a[%a_index] : memref<430080xf32>
          %bv = memref.load %b[%b_index] : memref<129024xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<491520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<491520xf32>, %out: memref<122880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c192 = arith.constant 192 : index
    %c64 = arith.constant 64 : index
    %c122880 = arith.constant 122880 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c192 : index
      %b = arith.divui %r, %c192 : index
      %bp0 = arith.muli %b, %c64 : index
      %obase = arith.muli %r, %c64 : index
      scf.for %p = %zero to %c64 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c192 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c122880 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<491520xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<122880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_14(%x: memref<122880xf32>, %partial: memref<6144xf32>, %partial2: memref<6144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 12288 : index
    %chunk = arith.constant 20 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<122880xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<122880xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<6144xf32>
        memref.store %t2, %partial2[%out_index] : memref<6144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_14(%x: memref<122880xf32>, %partial: memref<6144xf32>, %partial2: memref<6144xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %running_mean: memref<192xf32>, %running_var: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
    %hw = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<122880xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<6144xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<6144xf32>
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
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<192xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<192xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<192xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_15(%x: memref<122880xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<122880xf32>
      %mean = memref.load %save_mean[%channel] : memref<192xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<192xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<192xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<192xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<122880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_5(%input: memref<122880xf32>, %weight: memref<221184xf32>, %output: memref<737280xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 1152 : index
    %plane = arith.constant 64 : index
    %batch_stride = arith.constant 12288 : index
    %out_length = arith.constant 64 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 8 : index
    %stride_h = arith.constant 8 : index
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
          %x = memref.load %input[%address] : memref<122880xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<221184xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<737280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_15(%x: memref<737280xf32>, %partial: memref<36864xf32>, %partial2: memref<36864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 73728 : index
    %chunk = arith.constant 20 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<737280xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<737280xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<36864xf32>
        memref.store %t2, %partial2[%out_index] : memref<36864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_15(%x: memref<737280xf32>, %partial: memref<36864xf32>, %partial2: memref<36864xf32>, %save_mean: memref<1152xf32>, %save_invstd: memref<1152xf32>, %variance: memref<1152xf32>, %running_mean: memref<1152xf32>, %running_var: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
    %hw = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<737280xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<36864xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<36864xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<1152xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<1152xf32>
        memref.store %var, %variance[%slot_index] : memref<1152xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<1152xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<1152xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<1152xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<1152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_16(%x: memref<737280xf32>, %save_mean: memref<1152xf32>, %save_invstd: memref<1152xf32>, %weight: memref<1152xf32>, %bias: memref<1152xf32>, %y: memref<737280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 1152 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<737280xf32>
      %mean = memref.load %save_mean[%channel] : memref<1152xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1152xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1152xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1152xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<737280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_5(%input: memref<737280xf32>, %weight: memref<10368xf32>, %output: memref<737280xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1152 = arith.constant 1152 : index
    %c1 = arith.constant 1 : index
    %c73728 = arith.constant 73728 : index
    %c64 = arith.constant 64 : index
    %c9 = arith.constant 9 : index
    %c8 = arith.constant 8 : index
    %c3 = arith.constant 3 : index
    %c7 = arith.constant 7 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1152 : index
      %channel = arith.remui %r, %c1152 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c73728 : index
      %gbase = arith.muli %group, %c64 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c64 : index
      scf.for %p = %zero to %c64 step %one {
        %oh = arith.divui %p, %c8 : index
        %ow = arith.remui %p, %c8 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c9 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c7 : index
          %ic_h = arith.remui %sh_h, %c8 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c9 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c7 : index
          %ic_w = arith.remui %sh_w, %c8 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c64 : index
          %rowo = arith.muli %ic_h, %c8 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<737280xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<10368xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<737280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_1(%input: memref<737280xf32>, %output: memref<737280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c1152 = arith.constant 1152 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c73728 = arith.constant 73728 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c1152 : index
      %bp = arith.divui %i, %c1152 : index
      %b = arith.divui %bp, %c64 : index
      %p = arith.remui %bp, %c64 : index
      %oh = arith.divui %p, %c8 : index
      %ow = arith.remui %p, %c8 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c73728 : index
      %chan = arith.muli %icl, %c64 : index
      %rowo = arith.muli %pc_h, %c8 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<737280xf32>
      memref.store %xl, %output[%i] : memref<737280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<737280xf32>, %b: memref<368640xf32>, %c: memref<819200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 320 : index
    %pb = arith.constant 1152 : index
    %rb = arith.constant 640 : index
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
          %av = memref.load %a[%a_index] : memref<737280xf32>
          %bv = memref.load %b[%b_index] : memref<368640xf32>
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
        memref.store %dot, %c[%c_index] : memref<819200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_1(%w: memref<819200xf32>, %out: memref<204800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c320 = arith.constant 320 : index
    %c64 = arith.constant 64 : index
    %c204800 = arith.constant 204800 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c320 : index
      %b = arith.divui %r, %c320 : index
      %bp0 = arith.muli %b, %c64 : index
      %obase = arith.muli %r, %c64 : index
      scf.for %p = %zero to %c64 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c320 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c204800 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<819200xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<204800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_16(%x: memref<204800xf32>, %partial: memref<10240xf32>, %partial2: memref<10240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 20480 : index
    %chunk = arith.constant 20 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<204800xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<204800xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<10240xf32>
        memref.store %t2, %partial2[%out_index] : memref<10240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_16(%x: memref<204800xf32>, %partial: memref<10240xf32>, %partial2: memref<10240xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %variance: memref<320xf32>, %running_mean: memref<320xf32>, %running_var: memref<320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
    %hw = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<204800xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<10240xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<10240xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<320xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<320xf32>
        memref.store %var, %variance[%slot_index] : memref<320xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<320xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<320xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<320xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_17(%x: memref<204800xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %weight: memref<320xf32>, %bias: memref<320xf32>, %y: memref<204800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 320 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<204800xf32>
      %mean = memref.load %save_mean[%channel] : memref<320xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<320xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<320xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<320xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<204800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_2(%input: memref<204800xf32>, %output: memref<204800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c320 = arith.constant 320 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c20480 = arith.constant 20480 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c320 : index
      %bp = arith.divui %i, %c320 : index
      %b = arith.divui %bp, %c64 : index
      %p = arith.remui %bp, %c64 : index
      %oh = arith.divui %p, %c8 : index
      %ow = arith.remui %p, %c8 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c20480 : index
      %chan = arith.muli %icl, %c64 : index
      %rowo = arith.muli %pc_h, %c8 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<204800xf32>
      memref.store %xl, %output[%i] : memref<204800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<204800xf32>, %b: memref<409600xf32>, %c: memref<819200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 320 : index
    %n = arith.constant 1280 : index
    %pb = arith.constant 320 : index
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
          %av = memref.load %a[%a_index] : memref<204800xf32>
          %bv = memref.load %b[%b_index] : memref<409600xf32>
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
        memref.store %dot, %c[%c_index] : memref<819200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_2(%w: memref<819200xf32>, %out: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c64 : index
      %r = arith.divui %i, %c64 : index
      %channel = arith.remui %r, %c1280 : index
      %b = arith.divui %r, %c1280 : index
      %bp0 = arith.muli %b, %c64 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c1280 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<819200xf32>
      memref.store %v, %out[%i] : memref<819200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_17(%x: memref<819200xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 81920 : index
    %chunk = arith.constant 20 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<819200xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<819200xf32>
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

  func.func @bn_reduce_shifted_17(%x: memref<819200xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %variance: memref<1280xf32>, %running_mean: memref<1280xf32>, %running_var: memref<1280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
    %hw = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<819200xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<1280xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<1280xf32>
        memref.store %var, %variance[%slot_index] : memref<1280xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<1280xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<1280xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<1280xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<1280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_18(%x: memref<819200xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %weight: memref<1280xf32>, %bias: memref<1280xf32>, %y: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 1280 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<819200xf32>
      %mean = memref.load %save_mean[%channel] : memref<1280xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1280xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1280xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1280xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<819200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<819200xf32>, %output: memref<12800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 8 : index
    %width = arith.constant 8 : index
    %plane = arith.constant 64 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1280 : index
    %outer_pitch = arith.constant 81920 : index
    %lane_major = arith.constant 8 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x42800000 : f32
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
          %loaded = memref.load %input[%address] : memref<819200xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<12800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm(%a: memref<12800xf32>, %b: memref<1280000xf32>, %c: memref<10000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1280 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 1280 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<12800xf32>
          %bv = memref.load %b[%b_index] : memref<1280000xf32>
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
