module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s140: memref<1728000xf32>, %s0: memref<864xf32>, %s73: memref<1xi64>, %s76: memref<1xi64>, %s79: memref<1xi64>, %s82: memref<1xi64>, %s85: memref<1xi64>, %s88: memref<1xi64>, %s91: memref<1xi64>, %s94: memref<1xi64>, %s97: memref<1xi64>, %s100: memref<1xi64>, %s103: memref<1xi64>, %s106: memref<1xi64>, %s109: memref<1xi64>, %s112: memref<1xi64>, %s115: memref<1xi64>, %s118: memref<1xi64>, %s121: memref<1xi64>, %s124: memref<1xi64>, %s127: memref<1xi64>, %s130: memref<1xi64>, %s133: memref<1xi64>, %s136: memref<1xi64>, %s139: memref<1xi64>, %s71: memref<32xf32>, %s72: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s3: memref<1024xf32>, %s74: memref<32xf32>, %s75: memref<32xf32>, %s4: memref<32xf32>, %s5: memref<32xf32>, %s6: memref<288xf32>, %s77: memref<32xf32>, %s78: memref<32xf32>, %s7: memref<32xf32>, %s8: memref<32xf32>, %s154: memref<4608000xf32>, %s9: memref<512xf32>, %ws_conv_nhwc_krsc_2048_s13: memref<2048xf32>, %s80: memref<16xf32>, %s81: memref<16xf32>, %s10: memref<16xf32>, %s11: memref<16xf32>, %s159: memref<2304000xf32>, %s12: memref<1536xf32>, %s83: memref<96xf32>, %s84: memref<96xf32>, %s13: memref<96xf32>, %s14: memref<96xf32>, %s15: memref<864xf32>, %s86: memref<96xf32>, %s87: memref<96xf32>, %s16: memref<96xf32>, %s17: memref<96xf32>, %s169: memref<3456000xf32>, %s18: memref<2304xf32>, %ws_conv_nhwc_krsc_6144_s24: memref<6144xf32>, %s89: memref<24xf32>, %s90: memref<24xf32>, %s19: memref<24xf32>, %s20: memref<24xf32>, %s174: memref<864000xf32>, %s21: memref<3456xf32>, %s92: memref<144xf32>, %s93: memref<144xf32>, %s22: memref<144xf32>, %s23: memref<144xf32>, %s24: memref<1296xf32>, %s95: memref<144xf32>, %s96: memref<144xf32>, %s25: memref<144xf32>, %s26: memref<144xf32>, %s184: memref<1296000xf32>, %s27: memref<5760xf32>, %ws_conv_nhwc_krsc_9216_s35: memref<9216xf32>, %s98: memref<40xf32>, %s99: memref<40xf32>, %s28: memref<40xf32>, %s29: memref<40xf32>, %s189: memref<360000xf32>, %s30: memref<9600xf32>, %s101: memref<240xf32>, %s102: memref<240xf32>, %s31: memref<240xf32>, %s32: memref<240xf32>, %s33: memref<2160xf32>, %s104: memref<240xf32>, %s105: memref<240xf32>, %s34: memref<240xf32>, %s35: memref<240xf32>, %s199: memref<540000xf32>, %s36: memref<19200xf32>, %s107: memref<80xf32>, %s108: memref<80xf32>, %s37: memref<80xf32>, %s38: memref<80xf32>, %s204: memref<180000xf32>, %s39: memref<38400xf32>, %s110: memref<480xf32>, %s111: memref<480xf32>, %s40: memref<480xf32>, %s41: memref<480xf32>, %s42: memref<4320xf32>, %s113: memref<480xf32>, %s114: memref<480xf32>, %s43: memref<480xf32>, %s44: memref<480xf32>, %s214: memref<1080000xf32>, %s45: memref<53760xf32>, %s116: memref<112xf32>, %s117: memref<112xf32>, %s46: memref<112xf32>, %s47: memref<112xf32>, %s219: memref<252000xf32>, %s48: memref<75264xf32>, %s119: memref<672xf32>, %s120: memref<672xf32>, %s49: memref<672xf32>, %s50: memref<672xf32>, %s51: memref<6048xf32>, %s122: memref<672xf32>, %s123: memref<672xf32>, %s52: memref<672xf32>, %s53: memref<672xf32>, %s229: memref<430080xf32>, %s54: memref<129024xf32>, %s125: memref<192xf32>, %s126: memref<192xf32>, %s55: memref<192xf32>, %s56: memref<192xf32>, %s234: memref<122880xf32>, %s57: memref<221184xf32>, %s128: memref<1152xf32>, %s129: memref<1152xf32>, %s58: memref<1152xf32>, %s59: memref<1152xf32>, %s60: memref<10368xf32>, %s131: memref<1152xf32>, %s132: memref<1152xf32>, %s61: memref<1152xf32>, %s62: memref<1152xf32>, %s244: memref<737280xf32>, %s63: memref<368640xf32>, %s134: memref<320xf32>, %s135: memref<320xf32>, %s64: memref<320xf32>, %s65: memref<320xf32>, %s249: memref<204800xf32>, %s66: memref<409600xf32>, %s137: memref<1280xf32>, %s138: memref<1280xf32>, %s67: memref<1280xf32>, %s68: memref<1280xf32>, %s69: memref<1280000xf32>, %s70: memref<1000xf32>, %s259: memref<10000xf32>) {
    %c320 = arith.constant 320 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c4608000 = arith.constant 4608000 : index
    %c10240 = arith.constant 10240 : index
    %c14400 = arith.constant 14400 : index
    %c144000 = arith.constant 144000 : index
    %c2304000 = arith.constant 2304000 : index
    %c480 = arith.constant 480 : index
    %c2048 = arith.constant 2048 : index
    %c64 = arith.constant 64 : index
    %c16 = arith.constant 16 : index
    %c96 = arith.constant 96 : index
    %c288 = arith.constant 288 : index
    %c13824000 = arith.constant 13824000 : index
    %c1728000 = arith.constant 1728000 : index
    %c3456000 = arith.constant 3456000 : index
    %c6144 = arith.constant 6144 : index
    %c36000 = arith.constant 36000 : index
    %c864000 = arith.constant 864000 : index
    %c160 = arith.constant 160 : index
    %c24 = arith.constant 24 : index
    %c144 = arith.constant 144 : index
    %c5184000 = arith.constant 5184000 : index
    %c648000 = arith.constant 648000 : index
    %c1296000 = arith.constant 1296000 : index
    %c250 = arith.constant 250 : index
    %c9216 = arith.constant 9216 : index
    %c9000 = arith.constant 9000 : index
    %c360000 = arith.constant 360000 : index
    %c40 = arith.constant 40 : index
    %c240 = arith.constant 240 : index
    %c125 = arith.constant 125 : index
    %c2160000 = arith.constant 2160000 : index
    %c288000 = arith.constant 288000 : index
    %c540000 = arith.constant 540000 : index
    %c50 = arith.constant 50 : index
    %c6750 = arith.constant 6750 : index
    %c80 = arith.constant 80 : index
    %c180000 = arith.constant 180000 : index
    %c2250 = arith.constant 2250 : index
    %c1080000 = arith.constant 1080000 : index
    %c576000 = arith.constant 576000 : index
    %c13500 = arith.constant 13500 : index
    %c112 = arith.constant 112 : index
    %c252000 = arith.constant 252000 : index
    %c672 = arith.constant 672 : index
    %c1512000 = arith.constant 1512000 : index
    %c215040 = arith.constant 215040 : index
    %c430080 = arith.constant 430080 : index
    %c3840 = arith.constant 3840 : index
    %c192 = arith.constant 192 : index
    %c122880 = arith.constant 122880 : index
    %c1280 = arith.constant 1280 : index
    %c1152 = arith.constant 1152 : index
    %c737280 = arith.constant 737280 : index
    %c368640 = arith.constant 368640 : index
    %c204800 = arith.constant 204800 : index
    %c819200 = arith.constant 819200 : index
    %c10 = arith.constant 10 : index
    %s141 = memref.alloc() : memref<4608000xf32>
    %ws_bn_15360_a_s2 = memref.alloc() : memref<15360xf32>
    %ws_bn_15360_b_s2 = memref.alloc() : memref<15360xf32>
    %s144 = memref.alloc() : memref<32xf32>
    %s145 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s2 = memref.alloc() : memref<32xf32>
    %s146 = memref.alloc() : memref<4608000xf32>
    %ws_conv_wrep_10240_s5 = memref.alloc() : memref<10240xf32>
    %s147 = memref.alloc() : memref<4608000xf32>
    %ws_bn_15360_a_s6 = memref.alloc() : memref<15360xf32>
    %ws_bn_15360_b_s6 = memref.alloc() : memref<15360xf32>
    %s150 = memref.alloc() : memref<32xf32>
    %s151 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s6 = memref.alloc() : memref<32xf32>
    %s149 = memref.alloc() : memref<4608000xf32>
    %ws_nhwc_s149_v1 = memref.alloc() : memref<4608000xf32>
    %ws_dw_nhwc_even_2304000_s9 = memref.alloc() : memref<2304000xf32>
    %ws_dw_nhwc_odd_2304000_s9 = memref.alloc() : memref<2304000xf32>
    %s152 = memref.alloc() : memref<4608000xf32>
    %ws_bn_15360_a_s10 = memref.alloc() : memref<15360xf32>
    %ws_bn_15360_b_s10 = memref.alloc() : memref<15360xf32>
    %s155 = memref.alloc() : memref<32xf32>
    %s156 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s10 = memref.alloc() : memref<32xf32>
    %ws_conv_nhwc_part_9216000_s13 = memref.alloc() : memref<9216000xf32>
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
    %ws_dw_nhwc_even_1728000_s20 = memref.alloc() : memref<1728000xf32>
    %ws_dw_nhwc_odd_1728000_s20 = memref.alloc() : memref<1728000xf32>
    %s167 = memref.alloc() : memref<3456000xf32>
    %ws_bn_27648_a_s21 = memref.alloc() : memref<27648xf32>
    %ws_bn_27648_b_s21 = memref.alloc() : memref<27648xf32>
    %s170 = memref.alloc() : memref<96xf32>
    %s171 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s21 = memref.alloc() : memref<96xf32>
    %ws_conv_nhwc_part_2304000_s24 = memref.alloc() : memref<2304000xf32>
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
    %ws_dw_nhwc_even_648000_s31 = memref.alloc() : memref<648000xf32>
    %ws_dw_nhwc_odd_648000_s31 = memref.alloc() : memref<648000xf32>
    %s182 = memref.alloc() : memref<1296000xf32>
    %ws_bn_36000_a_s32 = memref.alloc() : memref<36000xf32>
    %ws_bn_36000_b_s32 = memref.alloc() : memref<36000xf32>
    %s185 = memref.alloc() : memref<144xf32>
    %s186 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s32 = memref.alloc() : memref<144xf32>
    %ws_conv_nhwc_part_576000_s35 = memref.alloc() : memref<576000xf32>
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
    %ws_dw_nhwc_even_288000_s42 = memref.alloc() : memref<288000xf32>
    %ws_dw_nhwc_odd_288000_s42 = memref.alloc() : memref<288000xf32>
    %s197 = memref.alloc() : memref<540000xf32>
    %ws_bn_12000_a_s43 = memref.alloc() : memref<12000xf32>
    %ws_bn_12000_b_s43 = memref.alloc() : memref<12000xf32>
    %s200 = memref.alloc() : memref<240xf32>
    %s201 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s43 = memref.alloc() : memref<240xf32>
    %ws_conv_nhwc_part_540000_s46 = memref.alloc() : memref<540000xf32>
    %s202 = memref.alloc() : memref<180000xf32>
    %ws_bn_4000_a_s47 = memref.alloc() : memref<4000xf32>
    %ws_bn_4000_b_s47 = memref.alloc() : memref<4000xf32>
    %s205 = memref.alloc() : memref<80xf32>
    %s206 = memref.alloc() : memref<80xf32>
    %ws_bn_80_var_s47 = memref.alloc() : memref<80xf32>
    %s207 = memref.alloc() : memref<1080000xf32>
    %s210 = memref.alloc() : memref<480xf32>
    %s211 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s50 = memref.alloc() : memref<480xf32>
    %s209 = memref.alloc() : memref<1080000xf32>
    %ws_dw_nhwc_even_576000_s53 = memref.alloc() : memref<576000xf32>
    %ws_dw_nhwc_odd_576000_s53 = memref.alloc() : memref<576000xf32>
    %s212 = memref.alloc() : memref<1080000xf32>
    %s215 = memref.alloc() : memref<480xf32>
    %s216 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s54 = memref.alloc() : memref<480xf32>
    %ws_conv_nhwc_part_1512000_s57 = memref.alloc() : memref<1512000xf32>
    %s217 = memref.alloc() : memref<252000xf32>
    %ws_bn_5600_a_s58 = memref.alloc() : memref<5600xf32>
    %ws_bn_5600_b_s58 = memref.alloc() : memref<5600xf32>
    %s220 = memref.alloc() : memref<112xf32>
    %s221 = memref.alloc() : memref<112xf32>
    %ws_bn_112_var_s58 = memref.alloc() : memref<112xf32>
    %s222 = memref.alloc() : memref<1512000xf32>
    %s225 = memref.alloc() : memref<672xf32>
    %s226 = memref.alloc() : memref<672xf32>
    %ws_bn_672_var_s61 = memref.alloc() : memref<672xf32>
    %s224 = memref.alloc() : memref<1512000xf32>
    %ws_dw_nhwc_even_215040_s64 = memref.alloc() : memref<215040xf32>
    %ws_dw_nhwc_odd_215040_s64 = memref.alloc() : memref<215040xf32>
    %s227 = memref.alloc() : memref<430080xf32>
    %s230 = memref.alloc() : memref<672xf32>
    %s231 = memref.alloc() : memref<672xf32>
    %ws_bn_672_var_s65 = memref.alloc() : memref<672xf32>
    %ws_conv_nhwc_part_737280_s68 = memref.alloc() : memref<737280xf32>
    %s232 = memref.alloc() : memref<122880xf32>
    %s235 = memref.alloc() : memref<192xf32>
    %s236 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s69 = memref.alloc() : memref<192xf32>
    %ws_conv_nhwc_part_1474560_s71 = memref.alloc() : memref<1474560xf32>
    %s237 = memref.alloc() : memref<737280xf32>
    %s240 = memref.alloc() : memref<1152xf32>
    %s241 = memref.alloc() : memref<1152xf32>
    %ws_bn_1152_var_s72 = memref.alloc() : memref<1152xf32>
    %s239 = memref.alloc() : memref<737280xf32>
    %ws_dw_nhwc_even_368640_s75 = memref.alloc() : memref<368640xf32>
    %ws_dw_nhwc_odd_368640_s75 = memref.alloc() : memref<368640xf32>
    %s242 = memref.alloc() : memref<737280xf32>
    %s245 = memref.alloc() : memref<1152xf32>
    %s246 = memref.alloc() : memref<1152xf32>
    %ws_bn_1152_var_s76 = memref.alloc() : memref<1152xf32>
    %ws_conv_nhwc_part_1228800_s79 = memref.alloc() : memref<1228800xf32>
    %s247 = memref.alloc() : memref<204800xf32>
    %s250 = memref.alloc() : memref<320xf32>
    %s251 = memref.alloc() : memref<320xf32>
    %ws_bn_320_var_s80 = memref.alloc() : memref<320xf32>
    %ws_conv_nhwc_part_1638400_s82 = memref.alloc() : memref<1638400xf32>
    %s252 = memref.alloc() : memref<819200xf32>
    %s255 = memref.alloc() : memref<1280xf32>
    %s256 = memref.alloc() : memref<1280xf32>
    %ws_bn_1280_var_s83 = memref.alloc() : memref<1280xf32>
    %s257 = memref.alloc() : memref<819200xf32>
    %ws_nchw_s257_v2 = memref.alloc() : memref<819200xf32>
    %s258 = memref.alloc() : memref<12800xf32>
    func.call @conv2d(%s140, %s0, %s141, %c320) {kcert.stage = "s0_nchw_conv"} : (memref<1728000xf32>, memref<864xf32>, memref<4608000xf32>, index) -> ()
    func.call @tensor_op(%s73, %s76, %s79, %s82, %s85, %s88, %s91, %s94, %s97, %s100, %s103, %s106, %s109, %s112, %s115, %s118, %s121, %s124, %s127, %s130, %s133, %s136, %s139, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s141, %ws_bn_15360_a_s2, %ws_bn_15360_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s141, %ws_bn_15360_a_s2, %ws_bn_15360_b_s2, %s144, %s145, %ws_bn_32_var_s2, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s71, %s72, %s144, %ws_bn_32_var_s2, %c32) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s141, %s144, %s145, %s1, %s2, %s146, %c4608000) {kcert.stage = "s3_archived_bn_apply"} : (memref<4608000xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4608000xf32>, index) -> ()
    func.call @conv_weight_replicate(%s3, %ws_conv_wrep_10240_s5, %c10240) {kcert.stage = "s5_archived_conv_grouped_gemm_0"} : (memref<1024xf32>, memref<10240xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_10240_s5, %s146, %s147, %c320, %c14400, %c32) {kcert.stage = "s5_archived_conv_grouped_gemm_1"} : (memref<10240xf32>, memref<4608000xf32>, memref<4608000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted(%s147, %ws_bn_15360_a_s6, %ws_bn_15360_b_s6, %c32) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s147, %ws_bn_15360_a_s6, %ws_bn_15360_b_s6, %s150, %s151, %ws_bn_32_var_s6, %c32) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s74, %s75, %s150, %ws_bn_32_var_s6, %c32) {kcert.stage = "s6_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_0(%s147, %s150, %s151, %s4, %s5, %s149, %c4608000) {kcert.stage = "s7_archived_bn_apply"} : (memref<4608000xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4608000xf32>, index) -> ()
    func.call @to_nhwc(%s149, %ws_nhwc_s149_v1, %c144000) {kcert.stage = "s9_nhwc_depthwise_0"} : (memref<4608000xf32>, memref<4608000xf32>, index) -> ()
    func.call @depthwise_pair(%ws_nhwc_s149_v1, %s6, %ws_dw_nhwc_even_2304000_s9, %ws_dw_nhwc_odd_2304000_s9, %c2304000) {kcert.stage = "s9_nhwc_depthwise_1"} : (memref<4608000xf32>, memref<288xf32>, memref<2304000xf32>, memref<2304000xf32>, index) -> ()
    func.call @unpack_pairs_nhwc(%ws_dw_nhwc_even_2304000_s9, %ws_dw_nhwc_odd_2304000_s9, %s152, %c4608000) {kcert.stage = "s9_nhwc_depthwise_2"} : (memref<2304000xf32>, memref<2304000xf32>, memref<4608000xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s152, %ws_bn_15360_a_s10, %ws_bn_15360_b_s10, %c480) {kcert.stage = "s10_nhwc_bn_stats_0"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s152, %ws_bn_15360_a_s10, %ws_bn_15360_b_s10, %s155, %s156, %ws_bn_32_var_s10, %c32) {kcert.stage = "s10_nhwc_bn_stats_1"} : (memref<4608000xf32>, memref<15360xf32>, memref<15360xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s77, %s78, %s155, %ws_bn_32_var_s10, %c32) {kcert.stage = "s10_nhwc_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_1(%s152, %s155, %s156, %s7, %s8, %s154, %c4608000) {kcert.stage = "s11_nhwc_bn_apply"} : (memref<4608000xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4608000xf32>, index) -> ()
    func.call @conv_krsc(%s9, %ws_conv_nhwc_krsc_2048_s13, %c2048) {kcert.stage = "s13_nhwc_conv_0"} : (memref<512xf32>, memref<2048xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%s154, %ws_conv_nhwc_krsc_2048_s13, %ws_conv_nhwc_part_9216000_s13, %c144000, %c64, %c32) {kcert.stage = "s13_nhwc_conv_1"} : (memref<4608000xf32>, memref<2048xf32>, memref<9216000xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_9216000_s13, %s157, %c2304000) {kcert.stage = "s13_nhwc_conv_2"} : (memref<9216000xf32>, memref<2304000xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s157, %ws_bn_7680_a_s14, %ws_bn_7680_b_s14, %c480) {kcert.stage = "s14_nhwc_bn_stats_0"} : (memref<2304000xf32>, memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s157, %ws_bn_7680_a_s14, %ws_bn_7680_b_s14, %s160, %s161, %ws_bn_16_var_s14, %c16) {kcert.stage = "s14_nhwc_bn_stats_1"} : (memref<2304000xf32>, memref<7680xf32>, memref<7680xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @bn_update_0(%s80, %s81, %s160, %ws_bn_16_var_s14, %c16) {kcert.stage = "s14_nhwc_bn_stats_2"} : (memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @bn_apply_2(%s157, %s160, %s161, %s10, %s11, %s159, %c2304000) {kcert.stage = "s15_nhwc_bn_apply"} : (memref<2304000xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<2304000xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%s159, %s12, %s162, %c144000, %c96, %c16) {kcert.stage = "s16_nhwc_conv"} : (memref<2304000xf32>, memref<1536xf32>, memref<13824000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s162, %ws_bn_27648_a_s17, %ws_bn_27648_b_s17, %c288) {kcert.stage = "s17_nhwc_bn_stats_0"} : (memref<13824000xf32>, memref<27648xf32>, memref<27648xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s162, %ws_bn_27648_a_s17, %ws_bn_27648_b_s17, %s165, %s166, %ws_bn_96_var_s17, %s83, %s84, %c96) {kcert.stage = "s17_nhwc_bn_stats_1"} : (memref<13824000xf32>, memref<27648xf32>, memref<27648xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_3(%s162, %s165, %s166, %s13, %s14, %s164, %c13824000) {kcert.stage = "s18_nhwc_bn_apply"} : (memref<13824000xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<13824000xf32>, index) -> ()
    func.call @depthwise_pair_0(%s164, %s15, %ws_dw_nhwc_even_1728000_s20, %ws_dw_nhwc_odd_1728000_s20, %c1728000) {kcert.stage = "s20_nhwc_depthwise_0"} : (memref<13824000xf32>, memref<864xf32>, memref<1728000xf32>, memref<1728000xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_0(%ws_dw_nhwc_even_1728000_s20, %ws_dw_nhwc_odd_1728000_s20, %s167, %c3456000) {kcert.stage = "s20_nhwc_depthwise_1"} : (memref<1728000xf32>, memref<1728000xf32>, memref<3456000xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s167, %ws_bn_27648_a_s21, %ws_bn_27648_b_s21, %c288) {kcert.stage = "s21_nhwc_bn_stats_0"} : (memref<3456000xf32>, memref<27648xf32>, memref<27648xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s167, %ws_bn_27648_a_s21, %ws_bn_27648_b_s21, %s170, %s171, %ws_bn_96_var_s21, %s86, %s87, %c96) {kcert.stage = "s21_nhwc_bn_stats_1"} : (memref<3456000xf32>, memref<27648xf32>, memref<27648xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_4(%s167, %s170, %s171, %s16, %s17, %s169, %c3456000) {kcert.stage = "s22_nhwc_bn_apply"} : (memref<3456000xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<3456000xf32>, index) -> ()
    func.call @conv_krsc_0(%s18, %ws_conv_nhwc_krsc_6144_s24, %c6144) {kcert.stage = "s24_nhwc_conv_0"} : (memref<2304xf32>, memref<6144xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%s169, %ws_conv_nhwc_krsc_6144_s24, %ws_conv_nhwc_part_2304000_s24, %c36000, %c64, %c96) {kcert.stage = "s24_nhwc_conv_1"} : (memref<3456000xf32>, memref<6144xf32>, memref<2304000xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2304000_s24, %s172, %c864000) {kcert.stage = "s24_nhwc_conv_2"} : (memref<2304000xf32>, memref<864000xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s172, %ws_bn_3840_a_s25, %ws_bn_3840_b_s25, %c160) {kcert.stage = "s25_nhwc_bn_stats_0"} : (memref<864000xf32>, memref<3840xf32>, memref<3840xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s172, %ws_bn_3840_a_s25, %ws_bn_3840_b_s25, %s175, %s176, %ws_bn_24_var_s25, %s89, %s90, %c24) {kcert.stage = "s25_nhwc_bn_stats_1"} : (memref<864000xf32>, memref<3840xf32>, memref<3840xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply_5(%s172, %s175, %s176, %s19, %s20, %s174, %c864000) {kcert.stage = "s26_nhwc_bn_apply"} : (memref<864000xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<864000xf32>, index) -> ()
    func.call @conv_nhwc_gemm_2(%s174, %s21, %s177, %c36000, %c144, %c24) {kcert.stage = "s27_nhwc_conv"} : (memref<864000xf32>, memref<3456xf32>, memref<5184000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_5(%s177, %ws_bn_41472_a_s28, %ws_bn_41472_b_s28, %c288) {kcert.stage = "s28_nhwc_bn_stats_0"} : (memref<5184000xf32>, memref<41472xf32>, memref<41472xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s177, %ws_bn_41472_a_s28, %ws_bn_41472_b_s28, %s180, %s181, %ws_bn_144_var_s28, %c144) {kcert.stage = "s28_nhwc_bn_stats_1"} : (memref<5184000xf32>, memref<41472xf32>, memref<41472xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_update_1(%s92, %s93, %s180, %ws_bn_144_var_s28, %c144) {kcert.stage = "s28_nhwc_bn_stats_2"} : (memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_6(%s177, %s180, %s181, %s22, %s23, %s179, %c5184000) {kcert.stage = "s29_nhwc_bn_apply"} : (memref<5184000xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<5184000xf32>, index) -> ()
    func.call @depthwise_pair_1(%s179, %s24, %ws_dw_nhwc_even_648000_s31, %ws_dw_nhwc_odd_648000_s31, %c648000) {kcert.stage = "s31_nhwc_depthwise_0"} : (memref<5184000xf32>, memref<1296xf32>, memref<648000xf32>, memref<648000xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_1(%ws_dw_nhwc_even_648000_s31, %ws_dw_nhwc_odd_648000_s31, %s182, %c1296000) {kcert.stage = "s31_nhwc_depthwise_1"} : (memref<648000xf32>, memref<648000xf32>, memref<1296000xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s182, %ws_bn_36000_a_s32, %ws_bn_36000_b_s32, %c250) {kcert.stage = "s32_nhwc_bn_stats_0"} : (memref<1296000xf32>, memref<36000xf32>, memref<36000xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s182, %ws_bn_36000_a_s32, %ws_bn_36000_b_s32, %s185, %s186, %ws_bn_144_var_s32, %c144) {kcert.stage = "s32_nhwc_bn_stats_1"} : (memref<1296000xf32>, memref<36000xf32>, memref<36000xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_update_2(%s95, %s96, %s185, %ws_bn_144_var_s32, %c144) {kcert.stage = "s32_nhwc_bn_stats_2"} : (memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_7(%s182, %s185, %s186, %s25, %s26, %s184, %c1296000) {kcert.stage = "s33_nhwc_bn_apply"} : (memref<1296000xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<1296000xf32>, index) -> ()
    func.call @conv_krsc_1(%s27, %ws_conv_nhwc_krsc_9216_s35, %c9216) {kcert.stage = "s35_nhwc_conv_0"} : (memref<5760xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%s184, %ws_conv_nhwc_krsc_9216_s35, %ws_conv_nhwc_part_576000_s35, %c9000, %c64, %c144) {kcert.stage = "s35_nhwc_conv_1"} : (memref<1296000xf32>, memref<9216xf32>, memref<576000xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_576000_s35, %s187, %c360000) {kcert.stage = "s35_nhwc_conv_2"} : (memref<576000xf32>, memref<360000xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s187, %ws_bn_10000_a_s36, %ws_bn_10000_b_s36, %c250) {kcert.stage = "s36_nhwc_bn_stats_0"} : (memref<360000xf32>, memref<10000xf32>, memref<10000xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s187, %ws_bn_10000_a_s36, %ws_bn_10000_b_s36, %s190, %s191, %ws_bn_40_var_s36, %c40) {kcert.stage = "s36_nhwc_bn_stats_1"} : (memref<360000xf32>, memref<10000xf32>, memref<10000xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, index) -> ()
    func.call @bn_update_3(%s98, %s99, %s190, %ws_bn_40_var_s36, %c40) {kcert.stage = "s36_nhwc_bn_stats_2"} : (memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, index) -> ()
    func.call @bn_apply_8(%s187, %s190, %s191, %s28, %s29, %s189, %c360000) {kcert.stage = "s37_nhwc_bn_apply"} : (memref<360000xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<40xf32>, memref<360000xf32>, index) -> ()
    func.call @conv_nhwc_gemm_4(%s189, %s30, %s192, %c9000, %c240, %c40) {kcert.stage = "s38_nhwc_conv"} : (memref<360000xf32>, memref<9600xf32>, memref<2160000xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s192, %ws_bn_30000_a_s39, %ws_bn_30000_b_s39, %c125) {kcert.stage = "s39_nhwc_bn_stats_0"} : (memref<2160000xf32>, memref<30000xf32>, memref<30000xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s192, %ws_bn_30000_a_s39, %ws_bn_30000_b_s39, %s195, %s196, %ws_bn_240_var_s39, %s101, %s102, %c240) {kcert.stage = "s39_nhwc_bn_stats_1"} : (memref<2160000xf32>, memref<30000xf32>, memref<30000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_9(%s192, %s195, %s196, %s31, %s32, %s194, %c2160000) {kcert.stage = "s40_nhwc_bn_apply"} : (memref<2160000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<2160000xf32>, index) -> ()
    func.call @depthwise_pair_2(%s194, %s33, %ws_dw_nhwc_even_288000_s42, %ws_dw_nhwc_odd_288000_s42, %c288000) {kcert.stage = "s42_nhwc_depthwise_0"} : (memref<2160000xf32>, memref<2160xf32>, memref<288000xf32>, memref<288000xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_2(%ws_dw_nhwc_even_288000_s42, %ws_dw_nhwc_odd_288000_s42, %s197, %c540000) {kcert.stage = "s42_nhwc_depthwise_1"} : (memref<288000xf32>, memref<288000xf32>, memref<540000xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s197, %ws_bn_12000_a_s43, %ws_bn_12000_b_s43, %c50) {kcert.stage = "s43_nhwc_bn_stats_0"} : (memref<540000xf32>, memref<12000xf32>, memref<12000xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s197, %ws_bn_12000_a_s43, %ws_bn_12000_b_s43, %s200, %s201, %ws_bn_240_var_s43, %c240) {kcert.stage = "s43_nhwc_bn_stats_1"} : (memref<540000xf32>, memref<12000xf32>, memref<12000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_4(%s104, %s105, %s200, %ws_bn_240_var_s43, %c240) {kcert.stage = "s43_nhwc_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_10(%s197, %s200, %s201, %s34, %s35, %s199, %c540000) {kcert.stage = "s44_nhwc_bn_apply"} : (memref<540000xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<540000xf32>, index) -> ()
    func.call @split_partials(%s199, %s36, %ws_conv_nhwc_part_540000_s46, %c6750, %c80, %c80) {kcert.stage = "s46_nhwc_conv_0"} : (memref<540000xf32>, memref<19200xf32>, memref<540000xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_part_540000_s46, %s202, %c180000) {kcert.stage = "s46_nhwc_conv_1"} : (memref<540000xf32>, memref<180000xf32>, index) -> ()
    func.call @bn_partials_shifted_10(%s202, %ws_bn_4000_a_s47, %ws_bn_4000_b_s47, %c50) {kcert.stage = "s47_nhwc_bn_stats_0"} : (memref<180000xf32>, memref<4000xf32>, memref<4000xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s202, %ws_bn_4000_a_s47, %ws_bn_4000_b_s47, %s205, %s206, %ws_bn_80_var_s47, %c80) {kcert.stage = "s47_nhwc_bn_stats_1"} : (memref<180000xf32>, memref<4000xf32>, memref<4000xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, index) -> ()
    func.call @bn_update_5(%s107, %s108, %s205, %ws_bn_80_var_s47, %c80) {kcert.stage = "s47_nhwc_bn_stats_2"} : (memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, index) -> ()
    func.call @bn_apply_11(%s202, %s205, %s206, %s37, %s38, %s204, %c180000) {kcert.stage = "s48_nhwc_bn_apply"} : (memref<180000xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<80xf32>, memref<180000xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s204, %s39, %s207, %c2250, %c480, %c80) {kcert.stage = "s49_nhwc_conv"} : (memref<180000xf32>, memref<38400xf32>, memref<1080000xf32>, index, index, index) -> ()
    func.call @bn_stats(%s207, %s210, %s211, %ws_bn_480_var_s50, %s110, %s111, %c480) {kcert.stage = "s50_nhwc_bn_stats_cta"} : (memref<1080000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_12(%s207, %s210, %s211, %s40, %s41, %s209, %c1080000) {kcert.stage = "s51_nhwc_bn_apply"} : (memref<1080000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<1080000xf32>, index) -> ()
    func.call @depthwise_pair_3(%s209, %s42, %ws_dw_nhwc_even_576000_s53, %ws_dw_nhwc_odd_576000_s53, %c576000) {kcert.stage = "s53_nhwc_depthwise_0"} : (memref<1080000xf32>, memref<4320xf32>, memref<576000xf32>, memref<576000xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_3(%ws_dw_nhwc_even_576000_s53, %ws_dw_nhwc_odd_576000_s53, %s212, %c1080000) {kcert.stage = "s53_nhwc_depthwise_1"} : (memref<576000xf32>, memref<576000xf32>, memref<1080000xf32>, index) -> ()
    func.call @bn_stats(%s212, %s215, %s216, %ws_bn_480_var_s54, %s113, %s114, %c480) {kcert.stage = "s54_nhwc_bn_stats_cta"} : (memref<1080000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_12(%s212, %s215, %s216, %s43, %s44, %s214, %c1080000) {kcert.stage = "s55_nhwc_bn_apply"} : (memref<1080000xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<1080000xf32>, index) -> ()
    func.call @split_partials_0(%s214, %s45, %ws_conv_nhwc_part_1512000_s57, %c13500, %c112, %c80) {kcert.stage = "s57_nhwc_conv_0"} : (memref<1080000xf32>, memref<53760xf32>, memref<1512000xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_1512000_s57, %s217, %c252000) {kcert.stage = "s57_nhwc_conv_1"} : (memref<1512000xf32>, memref<252000xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s217, %ws_bn_5600_a_s58, %ws_bn_5600_b_s58, %c50) {kcert.stage = "s58_nhwc_bn_stats_0"} : (memref<252000xf32>, memref<5600xf32>, memref<5600xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s217, %ws_bn_5600_a_s58, %ws_bn_5600_b_s58, %s220, %s221, %ws_bn_112_var_s58, %c112) {kcert.stage = "s58_nhwc_bn_stats_1"} : (memref<252000xf32>, memref<5600xf32>, memref<5600xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, index) -> ()
    func.call @bn_update_6(%s116, %s117, %s220, %ws_bn_112_var_s58, %c112) {kcert.stage = "s58_nhwc_bn_stats_2"} : (memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, index) -> ()
    func.call @bn_apply_13(%s217, %s220, %s221, %s46, %s47, %s219, %c252000) {kcert.stage = "s59_nhwc_bn_apply"} : (memref<252000xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<112xf32>, memref<252000xf32>, index) -> ()
    func.call @conv_nhwc_gemm_6(%s219, %s48, %s222, %c2250, %c672, %c112) {kcert.stage = "s60_nhwc_conv"} : (memref<252000xf32>, memref<75264xf32>, memref<1512000xf32>, index, index, index) -> ()
    func.call @bn_stats_0(%s222, %s225, %s226, %ws_bn_672_var_s61, %s119, %s120, %c672) {kcert.stage = "s61_nhwc_bn_stats_cta"} : (memref<1512000xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_apply_14(%s222, %s225, %s226, %s49, %s50, %s224, %c1512000) {kcert.stage = "s62_nhwc_bn_apply"} : (memref<1512000xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<1512000xf32>, index) -> ()
    func.call @depthwise_pair_4(%s224, %s51, %ws_dw_nhwc_even_215040_s64, %ws_dw_nhwc_odd_215040_s64, %c215040) {kcert.stage = "s64_nhwc_depthwise_0"} : (memref<1512000xf32>, memref<6048xf32>, memref<215040xf32>, memref<215040xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_4(%ws_dw_nhwc_even_215040_s64, %ws_dw_nhwc_odd_215040_s64, %s227, %c430080) {kcert.stage = "s64_nhwc_depthwise_1"} : (memref<215040xf32>, memref<215040xf32>, memref<430080xf32>, index) -> ()
    func.call @bn_stats_1(%s227, %s230, %s231, %ws_bn_672_var_s65, %s122, %s123, %c672) {kcert.stage = "s65_nhwc_bn_stats_cta"} : (memref<430080xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_apply_15(%s227, %s230, %s231, %s52, %s53, %s229, %c430080) {kcert.stage = "s66_nhwc_bn_apply"} : (memref<430080xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<430080xf32>, index) -> ()
    func.call @split_partials_1(%s229, %s54, %ws_conv_nhwc_part_737280_s68, %c3840, %c192, %c112) {kcert.stage = "s68_nhwc_conv_0"} : (memref<430080xf32>, memref<129024xf32>, memref<737280xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_part_737280_s68, %s232, %c122880) {kcert.stage = "s68_nhwc_conv_1"} : (memref<737280xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_stats_2(%s232, %s235, %s236, %ws_bn_192_var_s69, %s125, %s126, %c192) {kcert.stage = "s69_nhwc_bn_stats_cta"} : (memref<122880xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_16(%s232, %s235, %s236, %s55, %s56, %s234, %c122880) {kcert.stage = "s70_nhwc_bn_apply"} : (memref<122880xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<122880xf32>, index) -> ()
    func.call @split_partials_2(%s234, %s57, %ws_conv_nhwc_part_1474560_s71, %c1280, %c1152, %c96) {kcert.stage = "s71_nhwc_conv_0"} : (memref<122880xf32>, memref<221184xf32>, memref<1474560xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_1474560_s71, %s237, %c737280) {kcert.stage = "s71_nhwc_conv_1"} : (memref<1474560xf32>, memref<737280xf32>, index) -> ()
    func.call @bn_stats_3(%s237, %s240, %s241, %ws_bn_1152_var_s72, %s128, %s129, %c1152) {kcert.stage = "s72_nhwc_bn_stats_cta"} : (memref<737280xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_apply_17(%s237, %s240, %s241, %s58, %s59, %s239, %c737280) {kcert.stage = "s73_nhwc_bn_apply"} : (memref<737280xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<737280xf32>, index) -> ()
    func.call @depthwise_pair_5(%s239, %s60, %ws_dw_nhwc_even_368640_s75, %ws_dw_nhwc_odd_368640_s75, %c368640) {kcert.stage = "s75_nhwc_depthwise_0"} : (memref<737280xf32>, memref<10368xf32>, memref<368640xf32>, memref<368640xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_5(%ws_dw_nhwc_even_368640_s75, %ws_dw_nhwc_odd_368640_s75, %s242, %c737280) {kcert.stage = "s75_nhwc_depthwise_1"} : (memref<368640xf32>, memref<368640xf32>, memref<737280xf32>, index) -> ()
    func.call @bn_stats_3(%s242, %s245, %s246, %ws_bn_1152_var_s76, %s131, %s132, %c1152) {kcert.stage = "s76_nhwc_bn_stats_cta"} : (memref<737280xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_apply_17(%s242, %s245, %s246, %s61, %s62, %s244, %c737280) {kcert.stage = "s77_nhwc_bn_apply"} : (memref<737280xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<737280xf32>, index) -> ()
    func.call @split_partials_3(%s244, %s63, %ws_conv_nhwc_part_1228800_s79, %c3840, %c320, %c192) {kcert.stage = "s79_nhwc_conv_0"} : (memref<737280xf32>, memref<368640xf32>, memref<1228800xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_6(%ws_conv_nhwc_part_1228800_s79, %s247, %c204800) {kcert.stage = "s79_nhwc_conv_1"} : (memref<1228800xf32>, memref<204800xf32>, index) -> ()
    func.call @bn_stats_4(%s247, %s250, %s251, %ws_bn_320_var_s80, %s134, %s135, %c320) {kcert.stage = "s80_nhwc_bn_stats_cta"} : (memref<204800xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, index) -> ()
    func.call @bn_apply_18(%s247, %s250, %s251, %s64, %s65, %s249, %c204800) {kcert.stage = "s81_nhwc_bn_apply"} : (memref<204800xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<204800xf32>, index) -> ()
    func.call @split_partials_4(%s249, %s66, %ws_conv_nhwc_part_1638400_s82, %c1280, %c1280, %c160) {kcert.stage = "s82_nhwc_conv_0"} : (memref<204800xf32>, memref<409600xf32>, memref<1638400xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_7(%ws_conv_nhwc_part_1638400_s82, %s252, %c819200) {kcert.stage = "s82_nhwc_conv_1"} : (memref<1638400xf32>, memref<819200xf32>, index) -> ()
    func.call @bn_stats_5(%s252, %s255, %s256, %ws_bn_1280_var_s83, %s137, %s138, %c1280) {kcert.stage = "s83_nhwc_bn_stats_cta"} : (memref<819200xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, index) -> ()
    func.call @bn_apply_19(%s252, %s255, %s256, %s67, %s68, %s257, %c819200) {kcert.stage = "s84_nhwc_bn_apply"} : (memref<819200xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<819200xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s257, %ws_nchw_s257_v2, %c819200) {kcert.stage = "s86_archived_pool_0"} : (memref<819200xf32>, memref<819200xf32>, index) -> ()
    func.call @pool(%ws_nchw_s257_v2, %s258, %c10) {kcert.stage = "s86_archived_pool_1"} : (memref<819200xf32>, memref<12800xf32>, index) -> ()
    func.call @gemm_warp(%s258, %s69, %s70, %s259, %c10) {kcert.stage = "s87_archived_gemm_warp"} : (memref<12800xf32>, memref<1280000xf32>, memref<1000xf32>, memref<10000xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<1728000xf32>, %weight: memref<864xf32>, %output: memref<4608000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 57600 : index
    %batch_stride = arith.constant 172800 : index
    %out_length = arith.constant 14400 : index
    %terms = arith.constant 27 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 120 : index
    %stride_h = arith.constant 240 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 240 : index
    %extent_h = arith.constant 240 : index
    %shift_h = arith.constant 239 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 240 : index
    %extent_w = arith.constant 240 : index
    %shift_w = arith.constant 239 : index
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
          %x = memref.load %input[%address] : memref<1728000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<864xf32>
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
        memref.store %sum, %output[%out_index] : memref<4608000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @bn_reduce_shifted(%x: memref<4608000xf32>, %partial: memref<15360xf32>, %partial2: memref<15360xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<32xf32>, %running_var: memref<32xf32>, %save_mean: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x480CA000 : f32
    %fdegrees = arith.constant 0x480C9FC0 : f32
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

  func.func @conv_weight_replicate(%input: memref<1024xf32>, %output: memref<10240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c1024 : index
      %v = memref.load %input[%src] : memref<1024xf32>
      memref.store %v, %output[%i] : memref<10240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<10240xf32>, %b: memref<4608000xf32>, %c: memref<4608000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 14400 : index
    %rb = arith.constant 32 : index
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
          %av = memref.load %a[%a_index] : memref<10240xf32>
          %bv = memref.load %b[%b_index] : memref<4608000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4608000xf32>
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

  func.func @to_nhwc(%input: memref<4608000xf32>, %nhwc: memref<4608000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 14400 : index
    %bstride = arith.constant 460800 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 32 : index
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
          %x = memref.load %input[%addr] : memref<4608000xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<4608000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depthwise_pair(%input: memref<4608000xf32>, %weight: memref<288xf32>, %even: memref<2304000xf32>, %odd: memref<2304000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c60 = arith.constant 60 : index
    %c120 = arith.constant 120 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c460800 = arith.constant 460800 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c121 = arith.constant 121 : index
    %c119 = arith.constant 119 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c8 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c8 : index
      %pair = arith.remui %pixel, %c60 : index
      %row = arith.divui %pixel, %c60 : index
      %oy = arith.remui %row, %c120 : index
      %batch = arith.divui %row, %c120 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c460800 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c121 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c119 : index
      %x0 = arith.remui %x0shift, %c120 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c121 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c119 : index
      %x1 = arith.remui %x1shift, %c120 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c121 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c119 : index
      %x2 = arith.remui %x2shift, %c120 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c121 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c119 : index
      %x3 = arith.remui %x3shift, %c120 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c121 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c119 : index
      %y0 = arith.remui %y0shift, %c120 : index
      %row0 = arith.muli %y0, %c120 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c32 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<4608000xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c32 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<4608000xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c32 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<4608000xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c32 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<4608000xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<288xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<288xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<288xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c121 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c119 : index
      %y1 = arith.remui %y1shift, %c120 : index
      %row1 = arith.muli %y1, %c120 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c32 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<4608000xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c32 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<4608000xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c32 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<4608000xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c32 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<4608000xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<288xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<288xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<288xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c121 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c119 : index
      %y2 = arith.remui %y2shift, %c120 : index
      %row2 = arith.muli %y2, %c120 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c32 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<4608000xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c32 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<4608000xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c32 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<4608000xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c32 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<4608000xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<288xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<288xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<288xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<2304000xf32>
      memref.store %sum1_8, %odd[%i] : memref<2304000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc(%even: memref<2304000xf32>, %odd: memref<2304000xf32>, %out: memref<4608000xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c120 = arith.constant 120 : index
    %c60 = arith.constant 60 : index
    %c32 = arith.constant 32 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c8 : index
      %x = arith.remui %pix, %c120 : index
      %row = arith.divui %pix, %c120 : index
      %rowbase = arith.muli %row, %c60 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c32 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<2304000xf32>
      %b = memref.load %odd[%addr] : memref<2304000xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<4608000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<4608000xf32>, %partial: memref<15360xf32>, %partial2: memref<15360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %chw = arith.constant 460800 : index
    %channels = arith.constant 32 : index
    %chunk = arith.constant 300 : index
    %chunks = arith.constant 480 : index
    %per_plane = arith.constant 48 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<4608000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<4608000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<15360xf32>
        memref.store %t2, %partial2[%out_index] : memref<15360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<4608000xf32>, %partial: memref<15360xf32>, %partial2: memref<15360xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 480 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 32 : index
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
        %shift = memref.load %x[%channel] : memref<4608000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_1(%x: memref<4608000xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<4608000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 32 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_krsc(%w: memref<512xf32>, %out: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c8 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c16 : index
      %oo = arith.remui %o, %c16 : index
      %oi = arith.muli %oo, %c32 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<512xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm(%a: memref<4608000xf32>, %b: memref<2048xf32>, %c: memref<9216000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 32 : index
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
          %av = memref.load %a[%a_index] : memref<4608000xf32>
          %bv = memref.load %b[%b_index] : memref<2048xf32>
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
        memref.store %dot, %c[%c_index] : memref<9216000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<9216000xf32>, %out: memref<2304000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c4 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<9216000xf32>
      memref.store %v0, %out[%i] : memref<2304000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<2304000xf32>, %partial: memref<7680xf32>, %partial2: memref<7680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %chw = arith.constant 230400 : index
    %channels = arith.constant 16 : index
    %chunk = arith.constant 300 : index
    %chunks = arith.constant 480 : index
    %per_plane = arith.constant 48 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<2304000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<2304000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<7680xf32>
        memref.store %t2, %partial2[%out_index] : memref<7680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<2304000xf32>, %partial: memref<7680xf32>, %partial2: memref<7680xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %variance: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 480 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 16 : index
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
        %shift = memref.load %x[%channel] : memref<2304000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_0(%running_mean: memref<16xf32>, %running_var: memref<16xf32>, %save_mean: memref<16xf32>, %variance: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x480CA000 : f32
    %fdegrees = arith.constant 0x480C9FC0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<16xf32>
      %mean = memref.load %save_mean[%i] : memref<16xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<16xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<16xf32>
      %old_var = memref.load %running_var[%i] : memref<16xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<16xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_2(%x: memref<2304000xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %weight: memref<16xf32>, %bias: memref<16xf32>, %y: memref<2304000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_0(%a: memref<2304000xf32>, %b: memref<1536xf32>, %c: memref<13824000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16 : index
    %n = arith.constant 96 : index
    %pb = arith.constant 16 : index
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
          %av = memref.load %a[%a_index] : memref<2304000xf32>
          %bv = memref.load %b[%b_index] : memref<1536xf32>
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
        memref.store %dot, %c[%c_index] : memref<13824000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<13824000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %chw = arith.constant 1382400 : index
    %channels = arith.constant 96 : index
    %chunk = arith.constant 500 : index
    %chunks = arith.constant 288 : index
    %per_plane = arith.constant 28 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<13824000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<13824000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<27648xf32>
        memref.store %t2, %partial2[%out_index] : memref<27648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<13824000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 288 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 96 : index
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
        %shift = memref.load %x[%channel] : memref<13824000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_3(%x: memref<13824000xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<13824000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 14400 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @depthwise_pair_0(%input: memref<13824000xf32>, %weight: memref<864xf32>, %even: memref<1728000xf32>, %odd: memref<1728000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    %c30 = arith.constant 30 : index
    %c60 = arith.constant 60 : index
    %c2 = arith.constant 2 : index
    %c1382400 = arith.constant 1382400 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c121 = arith.constant 121 : index
    %c119 = arith.constant 119 : index
    %c120 = arith.constant 120 : index
    %c3 = arith.constant 3 : index
    %c96 = arith.constant 96 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c24 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c24 : index
      %pair = arith.remui %pixel, %c30 : index
      %row = arith.divui %pixel, %c30 : index
      %oy = arith.remui %row, %c60 : index
      %batch = arith.divui %row, %c60 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c1382400 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c121 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c119 : index
      %x0 = arith.remui %x0shift, %c120 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c121 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c119 : index
      %x1 = arith.remui %x1shift, %c120 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c121 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c119 : index
      %x2 = arith.remui %x2shift, %c120 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c121 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c119 : index
      %x3 = arith.remui %x3shift, %c120 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c121 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c119 : index
      %x4 = arith.remui %x4shift, %c120 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c121 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c119 : index
      %y0 = arith.remui %y0shift, %c120 : index
      %row0 = arith.muli %y0, %c120 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c96 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<13824000xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c96 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<13824000xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c96 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<13824000xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c96 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<13824000xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c96 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<13824000xf32>
      %t0_4 = arith.select %t0_4ok, %t0_4raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<864xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_2, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<864xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_3, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<864xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_4, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c121 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c119 : index
      %y1 = arith.remui %y1shift, %c120 : index
      %row1 = arith.muli %y1, %c120 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c96 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<13824000xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c96 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<13824000xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c96 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<13824000xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c96 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<13824000xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c96 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<13824000xf32>
      %t1_4 = arith.select %t1_4ok, %t1_4raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<864xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_2, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<864xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_3, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<864xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_4, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c121 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c119 : index
      %y2 = arith.remui %y2shift, %c120 : index
      %row2 = arith.muli %y2, %c120 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c96 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<13824000xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c96 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<13824000xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c96 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<13824000xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c96 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<13824000xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c96 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<13824000xf32>
      %t2_4 = arith.select %t2_4ok, %t2_4raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<864xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_2, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<864xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_3, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<864xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_4, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<1728000xf32>
      memref.store %sum1_8, %odd[%i] : memref<1728000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_0(%even: memref<1728000xf32>, %odd: memref<1728000xf32>, %out: memref<3456000xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c60 = arith.constant 60 : index
    %c30 = arith.constant 30 : index
    %c96 = arith.constant 96 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c24 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c24 : index
      %x = arith.remui %pix, %c60 : index
      %row = arith.divui %pix, %c60 : index
      %rowbase = arith.muli %row, %c30 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c96 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<1728000xf32>
      %b = memref.load %odd[%addr] : memref<1728000xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<3456000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<3456000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %chw = arith.constant 345600 : index
    %channels = arith.constant 96 : index
    %chunk = arith.constant 125 : index
    %chunks = arith.constant 288 : index
    %per_plane = arith.constant 28 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<3456000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<3456000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<27648xf32>
        memref.store %t2, %partial2[%out_index] : memref<27648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<3456000xf32>, %partial: memref<27648xf32>, %partial2: memref<27648xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 288 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 96 : index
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
        %shift = memref.load %x[%channel] : memref<3456000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_4(%x: memref<3456000xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<3456000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_krsc_0(%w: memref<2304xf32>, %out: memref<6144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    %c1 = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c24 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c24 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c24 : index
      %oo = arith.remui %o, %c24 : index
      %oi = arith.muli %oo, %c96 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<2304xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<6144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_1(%a: memref<3456000xf32>, %b: memref<6144xf32>, %c: memref<2304000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 96 : index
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
          %av = memref.load %a[%a_index] : memref<3456000xf32>
          %bv = memref.load %b[%b_index] : memref<6144xf32>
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
        memref.store %dot, %c[%c_index] : memref<2304000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<2304000xf32>, %out: memref<864000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c6 = arith.constant 6 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c6 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c6 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<2304000xf32>
      memref.store %v0, %out[%i] : memref<864000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<864000xf32>, %partial: memref<3840xf32>, %partial2: memref<3840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %chw = arith.constant 86400 : index
    %channels = arith.constant 24 : index
    %chunk = arith.constant 225 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<864000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<864000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<3840xf32>
        memref.store %t2, %partial2[%out_index] : memref<3840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<864000xf32>, %partial: memref<3840xf32>, %partial2: memref<3840xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %variance: memref<24xf32>, %running_mean: memref<24xf32>, %running_var: memref<24xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 24 : index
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
        %shift = memref.load %x[%channel] : memref<864000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_5(%x: memref<864000xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %y: memref<864000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 24 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_2(%a: memref<864000xf32>, %b: memref<3456xf32>, %c: memref<5184000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 24 : index
    %n = arith.constant 144 : index
    %pb = arith.constant 24 : index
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
          %av = memref.load %a[%a_index] : memref<864000xf32>
          %bv = memref.load %b[%b_index] : memref<3456xf32>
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
        memref.store %dot, %c[%c_index] : memref<5184000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_5(%x: memref<5184000xf32>, %partial: memref<41472xf32>, %partial2: memref<41472xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %chw = arith.constant 518400 : index
    %channels = arith.constant 144 : index
    %chunk = arith.constant 125 : index
    %chunks = arith.constant 288 : index
    %per_plane = arith.constant 28 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<5184000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<5184000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<41472xf32>
        memref.store %t2, %partial2[%out_index] : memref<41472xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_5(%x: memref<5184000xf32>, %partial: memref<41472xf32>, %partial2: memref<41472xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 288 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 144 : index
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
        %shift = memref.load %x[%channel] : memref<5184000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_1(%running_mean: memref<144xf32>, %running_var: memref<144xf32>, %save_mean: memref<144xf32>, %variance: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x470CA000 : f32
    %fdegrees = arith.constant 0x470C9F00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<144xf32>
      %mean = memref.load %save_mean[%i] : memref<144xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<144xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<144xf32>
      %old_var = memref.load %running_var[%i] : memref<144xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_6(%x: memref<5184000xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<5184000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3600 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @depthwise_pair_1(%input: memref<5184000xf32>, %weight: memref<1296xf32>, %even: memref<648000xf32>, %odd: memref<648000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    %c15 = arith.constant 15 : index
    %c30 = arith.constant 30 : index
    %c2 = arith.constant 2 : index
    %c518400 = arith.constant 518400 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c61 = arith.constant 61 : index
    %c59 = arith.constant 59 : index
    %c60 = arith.constant 60 : index
    %c3 = arith.constant 3 : index
    %c144 = arith.constant 144 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c36 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c36 : index
      %pair = arith.remui %pixel, %c15 : index
      %row = arith.divui %pixel, %c15 : index
      %oy = arith.remui %row, %c30 : index
      %batch = arith.divui %row, %c30 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c518400 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c61 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c59 : index
      %x0 = arith.remui %x0shift, %c60 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c61 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c59 : index
      %x1 = arith.remui %x1shift, %c60 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c61 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c59 : index
      %x2 = arith.remui %x2shift, %c60 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c61 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c59 : index
      %x3 = arith.remui %x3shift, %c60 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c61 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c59 : index
      %x4 = arith.remui %x4shift, %c60 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c61 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c59 : index
      %y0 = arith.remui %y0shift, %c60 : index
      %row0 = arith.muli %y0, %c60 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c144 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<5184000xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c144 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<5184000xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c144 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<5184000xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c144 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<5184000xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c144 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<5184000xf32>
      %t0_4 = arith.select %t0_4ok, %t0_4raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<1296xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_2, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<1296xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_3, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<1296xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_4, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c61 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c59 : index
      %y1 = arith.remui %y1shift, %c60 : index
      %row1 = arith.muli %y1, %c60 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c144 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<5184000xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c144 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<5184000xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c144 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<5184000xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c144 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<5184000xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c144 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<5184000xf32>
      %t1_4 = arith.select %t1_4ok, %t1_4raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<1296xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_2, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<1296xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_3, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<1296xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_4, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c61 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c59 : index
      %y2 = arith.remui %y2shift, %c60 : index
      %row2 = arith.muli %y2, %c60 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c144 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<5184000xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c144 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<5184000xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c144 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<5184000xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c144 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<5184000xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c144 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<5184000xf32>
      %t2_4 = arith.select %t2_4ok, %t2_4raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<1296xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_2, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<1296xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_3, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<1296xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_4, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<648000xf32>
      memref.store %sum1_8, %odd[%i] : memref<648000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_1(%even: memref<648000xf32>, %odd: memref<648000xf32>, %out: memref<1296000xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c30 = arith.constant 30 : index
    %c15 = arith.constant 15 : index
    %c144 = arith.constant 144 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c36 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c36 : index
      %x = arith.remui %pix, %c30 : index
      %row = arith.divui %pix, %c30 : index
      %rowbase = arith.muli %row, %c15 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c144 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<648000xf32>
      %b = memref.load %odd[%addr] : memref<648000xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<1296000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_6(%x: memref<1296000xf32>, %partial: memref<36000xf32>, %partial2: memref<36000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %chw = arith.constant 129600 : index
    %channels = arith.constant 144 : index
    %chunk = arith.constant 36 : index
    %chunks = arith.constant 250 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<1296000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<1296000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<36000xf32>
        memref.store %t2, %partial2[%out_index] : memref<36000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_6(%x: memref<1296000xf32>, %partial: memref<36000xf32>, %partial2: memref<36000xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 250 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 144 : index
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
        %shift = memref.load %x[%channel] : memref<1296000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<36000xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<36000xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_2(%running_mean: memref<144xf32>, %running_var: memref<144xf32>, %save_mean: memref<144xf32>, %variance: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x460CA000 : f32
    %fdegrees = arith.constant 0x460C9C00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<144xf32>
      %mean = memref.load %save_mean[%i] : memref<144xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<144xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<144xf32>
      %old_var = memref.load %running_var[%i] : memref<144xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_7(%x: memref<1296000xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<1296000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_krsc_1(%w: memref<5760xf32>, %out: memref<9216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    %c1 = arith.constant 1 : index
    %c40 = arith.constant 40 : index
    %c144 = arith.constant 144 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c36 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c36 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c40 : index
      %oo = arith.remui %o, %c40 : index
      %oi = arith.muli %oo, %c144 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<5760xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<9216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_3(%a: memref<1296000xf32>, %b: memref<9216xf32>, %c: memref<576000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 144 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 144 : index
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
          %av = memref.load %a[%a_index] : memref<1296000xf32>
          %bv = memref.load %b[%b_index] : memref<9216xf32>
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
        memref.store %dot, %c[%c_index] : memref<576000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_1(%w: memref<576000xf32>, %out: memref<360000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c10 = arith.constant 10 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c10 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c10 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<576000xf32>
      memref.store %v0, %out[%i] : memref<360000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_7(%x: memref<360000xf32>, %partial: memref<10000xf32>, %partial2: memref<10000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %chw = arith.constant 36000 : index
    %channels = arith.constant 40 : index
    %chunk = arith.constant 36 : index
    %chunks = arith.constant 250 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<360000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<360000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<10000xf32>
        memref.store %t2, %partial2[%out_index] : memref<10000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_7(%x: memref<360000xf32>, %partial: memref<10000xf32>, %partial2: memref<10000xf32>, %save_mean: memref<40xf32>, %save_invstd: memref<40xf32>, %variance: memref<40xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 250 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 40 : index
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
        %shift = memref.load %x[%channel] : memref<360000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_3(%running_mean: memref<40xf32>, %running_var: memref<40xf32>, %save_mean: memref<40xf32>, %variance: memref<40xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x460CA000 : f32
    %fdegrees = arith.constant 0x460C9C00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<40xf32>
      %mean = memref.load %save_mean[%i] : memref<40xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<40xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<40xf32>
      %old_var = memref.load %running_var[%i] : memref<40xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<40xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_8(%x: memref<360000xf32>, %save_mean: memref<40xf32>, %save_invstd: memref<40xf32>, %weight: memref<40xf32>, %bias: memref<40xf32>, %y: memref<360000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 40 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_4(%a: memref<360000xf32>, %b: memref<9600xf32>, %c: memref<2160000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 40 : index
    %n = arith.constant 240 : index
    %pb = arith.constant 40 : index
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
          %av = memref.load %a[%a_index] : memref<360000xf32>
          %bv = memref.load %b[%b_index] : memref<9600xf32>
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
        memref.store %dot, %c[%c_index] : memref<2160000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_8(%x: memref<2160000xf32>, %partial: memref<30000xf32>, %partial2: memref<30000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %chw = arith.constant 216000 : index
    %channels = arith.constant 240 : index
    %chunk = arith.constant 72 : index
    %chunks = arith.constant 125 : index
    %per_plane = arith.constant 12 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<2160000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<2160000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<30000xf32>
        memref.store %t2, %partial2[%out_index] : memref<30000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_8(%x: memref<2160000xf32>, %partial: memref<30000xf32>, %partial2: memref<30000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %variance: memref<240xf32>, %running_mean: memref<240xf32>, %running_var: memref<240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 125 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 240 : index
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
        %shift = memref.load %x[%channel] : memref<2160000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_9(%x: memref<2160000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<2160000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 900 : index
    %channels = arith.constant 240 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @depthwise_pair_2(%input: memref<2160000xf32>, %weight: memref<2160xf32>, %even: memref<288000xf32>, %odd: memref<288000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c60 = arith.constant 60 : index
    %c8 = arith.constant 8 : index
    %c15 = arith.constant 15 : index
    %c2 = arith.constant 2 : index
    %c216000 = arith.constant 216000 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c31 = arith.constant 31 : index
    %c29 = arith.constant 29 : index
    %c30 = arith.constant 30 : index
    %c3 = arith.constant 3 : index
    %c240 = arith.constant 240 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c60 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c60 : index
      %pair = arith.remui %pixel, %c8 : index
      %row = arith.divui %pixel, %c8 : index
      %oy = arith.remui %row, %c15 : index
      %batch = arith.divui %row, %c15 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c216000 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c31 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c29 : index
      %x0 = arith.remui %x0shift, %c30 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c31 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c29 : index
      %x1 = arith.remui %x1shift, %c30 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c31 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c29 : index
      %x2 = arith.remui %x2shift, %c30 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c31 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c29 : index
      %x3 = arith.remui %x3shift, %c30 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c31 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c29 : index
      %x4 = arith.remui %x4shift, %c30 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c31 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c29 : index
      %y0 = arith.remui %y0shift, %c30 : index
      %row0 = arith.muli %y0, %c30 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c240 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<2160000xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c240 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<2160000xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c240 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<2160000xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c240 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<2160000xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c240 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<2160000xf32>
      %t0_4 = arith.select %t0_4ok, %t0_4raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<2160xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_2, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<2160xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_3, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<2160xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_4, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c31 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c29 : index
      %y1 = arith.remui %y1shift, %c30 : index
      %row1 = arith.muli %y1, %c30 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c240 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<2160000xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c240 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<2160000xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c240 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<2160000xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c240 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<2160000xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c240 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<2160000xf32>
      %t1_4 = arith.select %t1_4ok, %t1_4raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<2160xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_2, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<2160xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_3, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<2160xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_4, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c31 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c29 : index
      %y2 = arith.remui %y2shift, %c30 : index
      %row2 = arith.muli %y2, %c30 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c240 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<2160000xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c240 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<2160000xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c240 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<2160000xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c240 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<2160000xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c240 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<2160000xf32>
      %t2_4 = arith.select %t2_4ok, %t2_4raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<2160xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_2, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<2160xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_3, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<2160xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_4, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<288000xf32>
      memref.store %sum1_8, %odd[%i] : memref<288000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_2(%even: memref<288000xf32>, %odd: memref<288000xf32>, %out: memref<540000xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c8 = arith.constant 8 : index
    %c240 = arith.constant 240 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c60 = arith.constant 60 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c60 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c60 : index
      %x = arith.remui %pix, %c15 : index
      %row = arith.divui %pix, %c15 : index
      %rowbase = arith.muli %row, %c8 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c240 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<288000xf32>
      %b = memref.load %odd[%addr] : memref<288000xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<540000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_9(%x: memref<540000xf32>, %partial: memref<12000xf32>, %partial2: memref<12000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 54000 : index
    %channels = arith.constant 240 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<540000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<540000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<12000xf32>
        memref.store %t2, %partial2[%out_index] : memref<12000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_9(%x: memref<540000xf32>, %partial: memref<12000xf32>, %partial2: memref<12000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %variance: memref<240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 240 : index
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
        %shift = memref.load %x[%channel] : memref<540000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_4(%running_mean: memref<240xf32>, %running_var: memref<240xf32>, %save_mean: memref<240xf32>, %variance: memref<240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<240xf32>
      %mean = memref.load %save_mean[%i] : memref<240xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<240xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<240xf32>
      %old_var = memref.load %running_var[%i] : memref<240xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_10(%x: memref<540000xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<540000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 240 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @split_partials(%a: memref<540000xf32>, %b: memref<19200xf32>, %c: memref<540000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 240 : index
    %n = arith.constant 80 : index
    %pb = arith.constant 240 : index
    %rb = arith.constant 2250 : index
    %sb = arith.constant 80 : index
    %sa = arith.constant 80 : index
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
          %av = memref.load %a[%a_index] : memref<540000xf32>
          %bv = memref.load %b[%b_index] : memref<19200xf32>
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
        memref.store %dot, %c[%c_index] : memref<540000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<540000xf32>, %out: memref<180000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c180000 = arith.constant 180000 : index
    %c360000 = arith.constant 360000 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<540000xf32>
      %q1 = arith.addi %i, %c180000 : index
      %v1 = memref.load %w[%q1] : memref<540000xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c360000 : index
      %v2 = memref.load %w[%q2] : memref<540000xf32>
      %s2 = arith.addf %s1, %v2 : f32
      memref.store %s2, %out[%i] : memref<180000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_10(%x: memref<180000xf32>, %partial: memref<4000xf32>, %partial2: memref<4000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 18000 : index
    %channels = arith.constant 80 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<180000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<180000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<4000xf32>
        memref.store %t2, %partial2[%out_index] : memref<4000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_10(%x: memref<180000xf32>, %partial: memref<4000xf32>, %partial2: memref<4000xf32>, %save_mean: memref<80xf32>, %save_invstd: memref<80xf32>, %variance: memref<80xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 80 : index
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
        %shift = memref.load %x[%channel] : memref<180000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_5(%running_mean: memref<80xf32>, %running_var: memref<80xf32>, %save_mean: memref<80xf32>, %variance: memref<80xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<80xf32>
      %mean = memref.load %save_mean[%i] : memref<80xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<80xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<80xf32>
      %old_var = memref.load %running_var[%i] : memref<80xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<80xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_11(%x: memref<180000xf32>, %save_mean: memref<80xf32>, %save_invstd: memref<80xf32>, %weight: memref<80xf32>, %bias: memref<80xf32>, %y: memref<180000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 80 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_5(%a: memref<180000xf32>, %b: memref<38400xf32>, %c: memref<1080000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 80 : index
    %n = arith.constant 480 : index
    %pb = arith.constant 80 : index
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
          %av = memref.load %a[%a_index] : memref<180000xf32>
          %bv = memref.load %b[%b_index] : memref<38400xf32>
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
        memref.store %dot, %c[%c_index] : memref<1080000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<1080000xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %variance: memref<480xf32>, %running_mean: memref<480xf32>, %running_var: memref<480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 108000 : index
    %channels = arith.constant 480 : index
    %d = arith.constant 2250 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<1080000xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<1080000xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_12(%x: memref<1080000xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<1080000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 480 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @depthwise_pair_3(%input: memref<1080000xf32>, %weight: memref<4320xf32>, %even: memref<576000xf32>, %odd: memref<576000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c120 = arith.constant 120 : index
    %c8 = arith.constant 8 : index
    %c15 = arith.constant 15 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c108000 = arith.constant 108000 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c16 = arith.constant 16 : index
    %c14 = arith.constant 14 : index
    %c3 = arith.constant 3 : index
    %c480 = arith.constant 480 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c120 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c120 : index
      %pair = arith.remui %pixel, %c8 : index
      %row = arith.divui %pixel, %c8 : index
      %oy = arith.remui %row, %c15 : index
      %batch = arith.divui %row, %c15 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c108000 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c16 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c14 : index
      %x0 = arith.remui %x0shift, %c15 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c16 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c14 : index
      %x1 = arith.remui %x1shift, %c15 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c16 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c14 : index
      %x2 = arith.remui %x2shift, %c15 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c16 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c14 : index
      %x3 = arith.remui %x3shift, %c15 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c16 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c14 : index
      %y0 = arith.remui %y0shift, %c15 : index
      %row0 = arith.muli %y0, %c15 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c480 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<1080000xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c480 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<1080000xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c480 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<1080000xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c480 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<1080000xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<4320xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<4320xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<4320xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c16 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c14 : index
      %y1 = arith.remui %y1shift, %c15 : index
      %row1 = arith.muli %y1, %c15 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c480 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<1080000xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c480 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<1080000xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c480 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<1080000xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c480 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<1080000xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<4320xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<4320xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<4320xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c16 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c14 : index
      %y2 = arith.remui %y2shift, %c15 : index
      %row2 = arith.muli %y2, %c15 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c480 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<1080000xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c480 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<1080000xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c480 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<1080000xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c480 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<1080000xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<4320xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<4320xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<4320xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<576000xf32>
      memref.store %sum1_8, %odd[%i] : memref<576000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_3(%even: memref<576000xf32>, %odd: memref<576000xf32>, %out: memref<1080000xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c8 = arith.constant 8 : index
    %c480 = arith.constant 480 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c120 = arith.constant 120 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c120 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c120 : index
      %x = arith.remui %pix, %c15 : index
      %row = arith.divui %pix, %c15 : index
      %rowbase = arith.muli %row, %c8 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c480 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<576000xf32>
      %b = memref.load %odd[%addr] : memref<576000xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<1080000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<1080000xf32>, %b: memref<53760xf32>, %c: memref<1512000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 112 : index
    %pb = arith.constant 480 : index
    %rb = arith.constant 2250 : index
    %sb = arith.constant 80 : index
    %sa = arith.constant 80 : index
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
          %av = memref.load %a[%a_index] : memref<1080000xf32>
          %bv = memref.load %b[%b_index] : memref<53760xf32>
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

  func.func @conv_nhwc_reduce_3(%w: memref<1512000xf32>, %out: memref<252000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c252000 = arith.constant 252000 : index
    %c504000 = arith.constant 504000 : index
    %c756000 = arith.constant 756000 : index
    %c1008000 = arith.constant 1008000 : index
    %c1260000 = arith.constant 1260000 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1512000xf32>
      %q1 = arith.addi %i, %c252000 : index
      %v1 = memref.load %w[%q1] : memref<1512000xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c504000 : index
      %v2 = memref.load %w[%q2] : memref<1512000xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c756000 : index
      %v3 = memref.load %w[%q3] : memref<1512000xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c1008000 : index
      %v4 = memref.load %w[%q4] : memref<1512000xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c1260000 : index
      %v5 = memref.load %w[%q5] : memref<1512000xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<252000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_11(%x: memref<252000xf32>, %partial: memref<5600xf32>, %partial2: memref<5600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 25200 : index
    %channels = arith.constant 112 : index
    %chunk = arith.constant 45 : index
    %chunks = arith.constant 50 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<252000xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<252000xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<5600xf32>
        memref.store %t2, %partial2[%out_index] : memref<5600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_11(%x: memref<252000xf32>, %partial: memref<5600xf32>, %partial2: memref<5600xf32>, %save_mean: memref<112xf32>, %save_invstd: memref<112xf32>, %variance: memref<112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 50 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 112 : index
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
        %shift = memref.load %x[%channel] : memref<252000xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_6(%running_mean: memref<112xf32>, %running_var: memref<112xf32>, %save_mean: memref<112xf32>, %variance: memref<112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<112xf32>
      %mean = memref.load %save_mean[%i] : memref<112xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<112xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<112xf32>
      %old_var = memref.load %running_var[%i] : memref<112xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_13(%x: memref<252000xf32>, %save_mean: memref<112xf32>, %save_invstd: memref<112xf32>, %weight: memref<112xf32>, %bias: memref<112xf32>, %y: memref<252000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 112 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_6(%a: memref<252000xf32>, %b: memref<75264xf32>, %c: memref<1512000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 112 : index
    %n = arith.constant 672 : index
    %pb = arith.constant 112 : index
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
          %av = memref.load %a[%a_index] : memref<252000xf32>
          %bv = memref.load %b[%b_index] : memref<75264xf32>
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
        memref.store %dot, %c[%c_index] : memref<1512000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_0(%x: memref<1512000xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %variance: memref<672xf32>, %running_mean: memref<672xf32>, %running_var: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %chw = arith.constant 151200 : index
    %channels = arith.constant 672 : index
    %d = arith.constant 2250 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x450CA000 : f32
    %fdegrees = arith.constant 0x450C9000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<1512000xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<1512000xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_14(%x: memref<1512000xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %weight: memref<672xf32>, %bias: memref<672xf32>, %y: memref<1512000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 225 : index
    %channels = arith.constant 672 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @depthwise_pair_4(%input: memref<1512000xf32>, %weight: memref<6048xf32>, %even: memref<215040xf32>, %odd: memref<215040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c168 = arith.constant 168 : index
    %c8 = arith.constant 8 : index
    %c2 = arith.constant 2 : index
    %c151200 = arith.constant 151200 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c14 = arith.constant 14 : index
    %c15 = arith.constant 15 : index
    %c3 = arith.constant 3 : index
    %c672 = arith.constant 672 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c168 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c168 : index
      %pair = arith.remui %pixel, %c4 : index
      %row = arith.divui %pixel, %c4 : index
      %oy = arith.remui %row, %c8 : index
      %batch = arith.divui %row, %c8 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c151200 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c16 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c14 : index
      %x0 = arith.remui %x0shift, %c15 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c16 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c14 : index
      %x1 = arith.remui %x1shift, %c15 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c16 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c14 : index
      %x2 = arith.remui %x2shift, %c15 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c16 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c14 : index
      %x3 = arith.remui %x3shift, %c15 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c16 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c14 : index
      %x4 = arith.remui %x4shift, %c15 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c16 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c14 : index
      %y0 = arith.remui %y0shift, %c15 : index
      %row0 = arith.muli %y0, %c15 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c672 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<1512000xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c672 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<1512000xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c672 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<1512000xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c672 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<1512000xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c672 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<1512000xf32>
      %t0_4 = arith.select %t0_4ok, %t0_4raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<6048xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_2, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<6048xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_3, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<6048xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_4, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c16 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c14 : index
      %y1 = arith.remui %y1shift, %c15 : index
      %row1 = arith.muli %y1, %c15 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c672 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<1512000xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c672 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<1512000xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c672 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<1512000xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c672 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<1512000xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c672 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<1512000xf32>
      %t1_4 = arith.select %t1_4ok, %t1_4raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<6048xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_2, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<6048xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_3, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<6048xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_4, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c16 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c14 : index
      %y2 = arith.remui %y2shift, %c15 : index
      %row2 = arith.muli %y2, %c15 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c672 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<1512000xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c672 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<1512000xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c672 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<1512000xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c672 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<1512000xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c672 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<1512000xf32>
      %t2_4 = arith.select %t2_4ok, %t2_4raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<6048xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_2, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<6048xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_3, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<6048xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_4, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<215040xf32>
      memref.store %sum1_8, %odd[%i] : memref<215040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_4(%even: memref<215040xf32>, %odd: memref<215040xf32>, %out: memref<430080xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c4 = arith.constant 4 : index
    %c672 = arith.constant 672 : index
    %c2 = arith.constant 2 : index
    %c168 = arith.constant 168 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c168 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c168 : index
      %x = arith.remui %pix, %c8 : index
      %row = arith.divui %pix, %c8 : index
      %rowbase = arith.muli %row, %c4 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c672 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<215040xf32>
      %b = memref.load %odd[%addr] : memref<215040xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<430080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_1(%x: memref<430080xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %variance: memref<672xf32>, %running_mean: memref<672xf32>, %running_var: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 43008 : index
    %channels = arith.constant 672 : index
    %d = arith.constant 640 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<430080xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<430080xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_15(%x: memref<430080xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %weight: memref<672xf32>, %bias: memref<672xf32>, %y: memref<430080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 672 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @split_partials_1(%a: memref<430080xf32>, %b: memref<129024xf32>, %c: memref<737280xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 672 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 672 : index
    %rb = arith.constant 640 : index
    %sb = arith.constant 112 : index
    %sa = arith.constant 112 : index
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
          %av = memref.load %a[%a_index] : memref<430080xf32>
          %bv = memref.load %b[%b_index] : memref<129024xf32>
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
        memref.store %dot, %c[%c_index] : memref<737280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_4(%w: memref<737280xf32>, %out: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c122880 = arith.constant 122880 : index
    %c245760 = arith.constant 245760 : index
    %c368640 = arith.constant 368640 : index
    %c491520 = arith.constant 491520 : index
    %c614400 = arith.constant 614400 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<737280xf32>
      %q1 = arith.addi %i, %c122880 : index
      %v1 = memref.load %w[%q1] : memref<737280xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c245760 : index
      %v2 = memref.load %w[%q2] : memref<737280xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c368640 : index
      %v3 = memref.load %w[%q3] : memref<737280xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c491520 : index
      %v4 = memref.load %w[%q4] : memref<737280xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c614400 : index
      %v5 = memref.load %w[%q5] : memref<737280xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<122880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_2(%x: memref<122880xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %running_mean: memref<192xf32>, %running_var: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 12288 : index
    %channels = arith.constant 192 : index
    %d = arith.constant 640 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<122880xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<122880xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_16(%x: memref<122880xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @split_partials_2(%a: memref<122880xf32>, %b: memref<221184xf32>, %c: memref<1474560xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 1152 : index
    %pb = arith.constant 192 : index
    %rb = arith.constant 640 : index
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
          %av = memref.load %a[%a_index] : memref<122880xf32>
          %bv = memref.load %b[%b_index] : memref<221184xf32>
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
        memref.store %dot, %c[%c_index] : memref<1474560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_5(%w: memref<1474560xf32>, %out: memref<737280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c737280 = arith.constant 737280 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1474560xf32>
      %q1 = arith.addi %i, %c737280 : index
      %v1 = memref.load %w[%q1] : memref<1474560xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<737280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_3(%x: memref<737280xf32>, %save_mean: memref<1152xf32>, %save_invstd: memref<1152xf32>, %variance: memref<1152xf32>, %running_mean: memref<1152xf32>, %running_var: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 73728 : index
    %channels = arith.constant 1152 : index
    %d = arith.constant 640 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<737280xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<737280xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_17(%x: memref<737280xf32>, %save_mean: memref<1152xf32>, %save_invstd: memref<1152xf32>, %weight: memref<1152xf32>, %bias: memref<1152xf32>, %y: memref<737280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 1152 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @depthwise_pair_5(%input: memref<737280xf32>, %weight: memref<10368xf32>, %even: memref<368640xf32>, %odd: memref<368640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c288 = arith.constant 288 : index
    %c8 = arith.constant 8 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c73728 = arith.constant 73728 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c7 = arith.constant 7 : index
    %c3 = arith.constant 3 : index
    %c1152 = arith.constant 1152 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c288 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c288 : index
      %pair = arith.remui %pixel, %c4 : index
      %row = arith.divui %pixel, %c4 : index
      %oy = arith.remui %row, %c8 : index
      %batch = arith.divui %row, %c8 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c73728 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c9 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c7 : index
      %x0 = arith.remui %x0shift, %c8 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c9 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c7 : index
      %x1 = arith.remui %x1shift, %c8 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c9 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c7 : index
      %x2 = arith.remui %x2shift, %c8 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c9 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c7 : index
      %x3 = arith.remui %x3shift, %c8 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c9 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c7 : index
      %y0 = arith.remui %y0shift, %c8 : index
      %row0 = arith.muli %y0, %c8 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c1152 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<737280xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c1152 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<737280xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c1152 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<737280xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c1152 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<737280xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<10368xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<10368xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<10368xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c9 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c7 : index
      %y1 = arith.remui %y1shift, %c8 : index
      %row1 = arith.muli %y1, %c8 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c1152 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<737280xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c1152 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<737280xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c1152 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<737280xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c1152 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<737280xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<10368xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<10368xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<10368xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c9 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c7 : index
      %y2 = arith.remui %y2shift, %c8 : index
      %row2 = arith.muli %y2, %c8 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c1152 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<737280xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c1152 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<737280xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c1152 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<737280xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c1152 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<737280xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<10368xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<10368xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<10368xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<368640xf32>
      memref.store %sum1_8, %odd[%i] : memref<368640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_5(%even: memref<368640xf32>, %odd: memref<368640xf32>, %out: memref<737280xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c4 = arith.constant 4 : index
    %c1152 = arith.constant 1152 : index
    %c2 = arith.constant 2 : index
    %c288 = arith.constant 288 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c288 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c288 : index
      %x = arith.remui %pix, %c8 : index
      %row = arith.divui %pix, %c8 : index
      %rowbase = arith.muli %row, %c4 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c1152 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<368640xf32>
      %b = memref.load %odd[%addr] : memref<368640xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<737280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<737280xf32>, %b: memref<368640xf32>, %c: memref<1228800xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 320 : index
    %pb = arith.constant 1152 : index
    %rb = arith.constant 640 : index
    %sb = arith.constant 192 : index
    %sa = arith.constant 192 : index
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
        memref.store %dot, %c[%c_index] : memref<1228800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_6(%w: memref<1228800xf32>, %out: memref<204800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c204800 = arith.constant 204800 : index
    %c409600 = arith.constant 409600 : index
    %c614400 = arith.constant 614400 : index
    %c819200 = arith.constant 819200 : index
    %c1024000 = arith.constant 1024000 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1228800xf32>
      %q1 = arith.addi %i, %c204800 : index
      %v1 = memref.load %w[%q1] : memref<1228800xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c409600 : index
      %v2 = memref.load %w[%q2] : memref<1228800xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c614400 : index
      %v3 = memref.load %w[%q3] : memref<1228800xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c819200 : index
      %v4 = memref.load %w[%q4] : memref<1228800xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c1024000 : index
      %v5 = memref.load %w[%q5] : memref<1228800xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<204800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_4(%x: memref<204800xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %variance: memref<320xf32>, %running_mean: memref<320xf32>, %running_var: memref<320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 20480 : index
    %channels = arith.constant 320 : index
    %d = arith.constant 640 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<204800xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<204800xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_18(%x: memref<204800xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %weight: memref<320xf32>, %bias: memref<320xf32>, %y: memref<204800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 320 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @split_partials_4(%a: memref<204800xf32>, %b: memref<409600xf32>, %c: memref<1638400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 320 : index
    %n = arith.constant 1280 : index
    %pb = arith.constant 320 : index
    %rb = arith.constant 640 : index
    %sb = arith.constant 160 : index
    %sa = arith.constant 160 : index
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
          %av = memref.load %a[%a_index] : memref<204800xf32>
          %bv = memref.load %b[%b_index] : memref<409600xf32>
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
        memref.store %dot, %c[%c_index] : memref<1638400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_7(%w: memref<1638400xf32>, %out: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c819200 = arith.constant 819200 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1638400xf32>
      %q1 = arith.addi %i, %c819200 : index
      %v1 = memref.load %w[%q1] : memref<1638400xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<819200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_5(%x: memref<819200xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %variance: memref<1280xf32>, %running_mean: memref<1280xf32>, %running_var: memref<1280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %chw = arith.constant 81920 : index
    %channels = arith.constant 1280 : index
    %d = arith.constant 640 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44200000 : f32
    %fdegrees = arith.constant 0x441FC000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<819200xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<819200xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_19(%x: memref<819200xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %weight: memref<1280xf32>, %bias: memref<1280xf32>, %y: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 64 : index
    %channels = arith.constant 1280 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_to_nchw(%src: memref<819200xf32>, %dst: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 64 : index
    %channels = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<819200xf32>
      memref.store %v, %dst[%i] : memref<819200xf32>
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

  func.func @gemm_warp(%x: memref<12800xf32>, %w: memref<1280000xf32>, %bias: memref<1000xf32>, %out: memref<10000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1000 : index
    %steps = arith.constant 40 : index
    %step_pitch = arith.constant 32 : index
    %x_pitch = arith.constant 1280 : index
    %w_pitch = arith.constant 1280 : index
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
          %xv0 = memref.load %x[%xi0] : memref<12800xf32>
          %wv0 = memref.load %w[%wi0] : memref<1280000xf32>
          %sum0 = math.fma %xv0, %wv0, %acc0 : f32
          %first0 = arith.cmpi eq, %column0, %zero : index
          %bsel0 = arith.select %first0, %bv, %initial : f32
          %xi1 = arith.addi %x_step, %column1 : index
          %wi1 = arith.addi %w_step, %column1 : index
          %xv1 = memref.load %x[%xi1] : memref<12800xf32>
          %wv1 = memref.load %w[%wi1] : memref<1280000xf32>
          %sum1 = math.fma %xv1, %wv1, %acc1 : f32
          %first1 = arith.cmpi eq, %column1, %zero : index
          %bsel1 = arith.select %first1, %bv, %initial : f32
          %xi2 = arith.addi %x_step, %column2 : index
          %wi2 = arith.addi %w_step, %column2 : index
          %xv2 = memref.load %x[%xi2] : memref<12800xf32>
          %wv2 = memref.load %w[%wi2] : memref<1280000xf32>
          %sum2 = math.fma %xv2, %wv2, %acc2 : f32
          %first2 = arith.cmpi eq, %column2, %zero : index
          %bsel2 = arith.select %first2, %bv, %initial : f32
          %xi3 = arith.addi %x_step, %column3 : index
          %wi3 = arith.addi %w_step, %column3 : index
          %xv3 = memref.load %x[%xi3] : memref<12800xf32>
          %wv3 = memref.load %w[%wi3] : memref<1280000xf32>
          %sum3 = math.fma %xv3, %wv3, %acc3 : f32
          %first3 = arith.cmpi eq, %column3, %zero : index
          %bsel3 = arith.select %first3, %bv, %initial : f32
          %xi4 = arith.addi %x_step, %column4 : index
          %wi4 = arith.addi %w_step, %column4 : index
          %xv4 = memref.load %x[%xi4] : memref<12800xf32>
          %wv4 = memref.load %w[%wi4] : memref<1280000xf32>
          %sum4 = math.fma %xv4, %wv4, %acc4 : f32
          %first4 = arith.cmpi eq, %column4, %zero : index
          %bsel4 = arith.select %first4, %bv, %initial : f32
          %xi5 = arith.addi %x_step, %column5 : index
          %wi5 = arith.addi %w_step, %column5 : index
          %xv5 = memref.load %x[%xi5] : memref<12800xf32>
          %wv5 = memref.load %w[%wi5] : memref<1280000xf32>
          %sum5 = math.fma %xv5, %wv5, %acc5 : f32
          %first5 = arith.cmpi eq, %column5, %zero : index
          %bsel5 = arith.select %first5, %bv, %initial : f32
          %xi6 = arith.addi %x_step, %column6 : index
          %wi6 = arith.addi %w_step, %column6 : index
          %xv6 = memref.load %x[%xi6] : memref<12800xf32>
          %wv6 = memref.load %w[%wi6] : memref<1280000xf32>
          %sum6 = math.fma %xv6, %wv6, %acc6 : f32
          %first6 = arith.cmpi eq, %column6, %zero : index
          %bsel6 = arith.select %first6, %bv, %initial : f32
          %xi7 = arith.addi %x_step, %column7 : index
          %wi7 = arith.addi %w_step, %column7 : index
          %xv7 = memref.load %x[%xi7] : memref<12800xf32>
          %wv7 = memref.load %w[%wi7] : memref<1280000xf32>
          %sum7 = math.fma %xv7, %wv7, %acc7 : f32
          %first7 = arith.cmpi eq, %column7, %zero : index
          %bsel7 = arith.select %first7, %bv, %initial : f32
          %xi8 = arith.addi %x_step, %column8 : index
          %wi8 = arith.addi %w_step, %column8 : index
          %xv8 = memref.load %x[%xi8] : memref<12800xf32>
          %wv8 = memref.load %w[%wi8] : memref<1280000xf32>
          %sum8 = math.fma %xv8, %wv8, %acc8 : f32
          %first8 = arith.cmpi eq, %column8, %zero : index
          %bsel8 = arith.select %first8, %bv, %initial : f32
          %xi9 = arith.addi %x_step, %column9 : index
          %wi9 = arith.addi %w_step, %column9 : index
          %xv9 = memref.load %x[%xi9] : memref<12800xf32>
          %wv9 = memref.load %w[%wi9] : memref<1280000xf32>
          %sum9 = math.fma %xv9, %wv9, %acc9 : f32
          %first9 = arith.cmpi eq, %column9, %zero : index
          %bsel9 = arith.select %first9, %bv, %initial : f32
          %xi10 = arith.addi %x_step, %column10 : index
          %wi10 = arith.addi %w_step, %column10 : index
          %xv10 = memref.load %x[%xi10] : memref<12800xf32>
          %wv10 = memref.load %w[%wi10] : memref<1280000xf32>
          %sum10 = math.fma %xv10, %wv10, %acc10 : f32
          %first10 = arith.cmpi eq, %column10, %zero : index
          %bsel10 = arith.select %first10, %bv, %initial : f32
          %xi11 = arith.addi %x_step, %column11 : index
          %wi11 = arith.addi %w_step, %column11 : index
          %xv11 = memref.load %x[%xi11] : memref<12800xf32>
          %wv11 = memref.load %w[%wi11] : memref<1280000xf32>
          %sum11 = math.fma %xv11, %wv11, %acc11 : f32
          %first11 = arith.cmpi eq, %column11, %zero : index
          %bsel11 = arith.select %first11, %bv, %initial : f32
          %xi12 = arith.addi %x_step, %column12 : index
          %wi12 = arith.addi %w_step, %column12 : index
          %xv12 = memref.load %x[%xi12] : memref<12800xf32>
          %wv12 = memref.load %w[%wi12] : memref<1280000xf32>
          %sum12 = math.fma %xv12, %wv12, %acc12 : f32
          %first12 = arith.cmpi eq, %column12, %zero : index
          %bsel12 = arith.select %first12, %bv, %initial : f32
          %xi13 = arith.addi %x_step, %column13 : index
          %wi13 = arith.addi %w_step, %column13 : index
          %xv13 = memref.load %x[%xi13] : memref<12800xf32>
          %wv13 = memref.load %w[%wi13] : memref<1280000xf32>
          %sum13 = math.fma %xv13, %wv13, %acc13 : f32
          %first13 = arith.cmpi eq, %column13, %zero : index
          %bsel13 = arith.select %first13, %bv, %initial : f32
          %xi14 = arith.addi %x_step, %column14 : index
          %wi14 = arith.addi %w_step, %column14 : index
          %xv14 = memref.load %x[%xi14] : memref<12800xf32>
          %wv14 = memref.load %w[%wi14] : memref<1280000xf32>
          %sum14 = math.fma %xv14, %wv14, %acc14 : f32
          %first14 = arith.cmpi eq, %column14, %zero : index
          %bsel14 = arith.select %first14, %bv, %initial : f32
          %xi15 = arith.addi %x_step, %column15 : index
          %wi15 = arith.addi %w_step, %column15 : index
          %xv15 = memref.load %x[%xi15] : memref<12800xf32>
          %wv15 = memref.load %w[%wi15] : memref<1280000xf32>
          %sum15 = math.fma %xv15, %wv15, %acc15 : f32
          %first15 = arith.cmpi eq, %column15, %zero : index
          %bsel15 = arith.select %first15, %bv, %initial : f32
          %xi16 = arith.addi %x_step, %column16 : index
          %wi16 = arith.addi %w_step, %column16 : index
          %xv16 = memref.load %x[%xi16] : memref<12800xf32>
          %wv16 = memref.load %w[%wi16] : memref<1280000xf32>
          %sum16 = math.fma %xv16, %wv16, %acc16 : f32
          %first16 = arith.cmpi eq, %column16, %zero : index
          %bsel16 = arith.select %first16, %bv, %initial : f32
          %xi17 = arith.addi %x_step, %column17 : index
          %wi17 = arith.addi %w_step, %column17 : index
          %xv17 = memref.load %x[%xi17] : memref<12800xf32>
          %wv17 = memref.load %w[%wi17] : memref<1280000xf32>
          %sum17 = math.fma %xv17, %wv17, %acc17 : f32
          %first17 = arith.cmpi eq, %column17, %zero : index
          %bsel17 = arith.select %first17, %bv, %initial : f32
          %xi18 = arith.addi %x_step, %column18 : index
          %wi18 = arith.addi %w_step, %column18 : index
          %xv18 = memref.load %x[%xi18] : memref<12800xf32>
          %wv18 = memref.load %w[%wi18] : memref<1280000xf32>
          %sum18 = math.fma %xv18, %wv18, %acc18 : f32
          %first18 = arith.cmpi eq, %column18, %zero : index
          %bsel18 = arith.select %first18, %bv, %initial : f32
          %xi19 = arith.addi %x_step, %column19 : index
          %wi19 = arith.addi %w_step, %column19 : index
          %xv19 = memref.load %x[%xi19] : memref<12800xf32>
          %wv19 = memref.load %w[%wi19] : memref<1280000xf32>
          %sum19 = math.fma %xv19, %wv19, %acc19 : f32
          %first19 = arith.cmpi eq, %column19, %zero : index
          %bsel19 = arith.select %first19, %bv, %initial : f32
          %xi20 = arith.addi %x_step, %column20 : index
          %wi20 = arith.addi %w_step, %column20 : index
          %xv20 = memref.load %x[%xi20] : memref<12800xf32>
          %wv20 = memref.load %w[%wi20] : memref<1280000xf32>
          %sum20 = math.fma %xv20, %wv20, %acc20 : f32
          %first20 = arith.cmpi eq, %column20, %zero : index
          %bsel20 = arith.select %first20, %bv, %initial : f32
          %xi21 = arith.addi %x_step, %column21 : index
          %wi21 = arith.addi %w_step, %column21 : index
          %xv21 = memref.load %x[%xi21] : memref<12800xf32>
          %wv21 = memref.load %w[%wi21] : memref<1280000xf32>
          %sum21 = math.fma %xv21, %wv21, %acc21 : f32
          %first21 = arith.cmpi eq, %column21, %zero : index
          %bsel21 = arith.select %first21, %bv, %initial : f32
          %xi22 = arith.addi %x_step, %column22 : index
          %wi22 = arith.addi %w_step, %column22 : index
          %xv22 = memref.load %x[%xi22] : memref<12800xf32>
          %wv22 = memref.load %w[%wi22] : memref<1280000xf32>
          %sum22 = math.fma %xv22, %wv22, %acc22 : f32
          %first22 = arith.cmpi eq, %column22, %zero : index
          %bsel22 = arith.select %first22, %bv, %initial : f32
          %xi23 = arith.addi %x_step, %column23 : index
          %wi23 = arith.addi %w_step, %column23 : index
          %xv23 = memref.load %x[%xi23] : memref<12800xf32>
          %wv23 = memref.load %w[%wi23] : memref<1280000xf32>
          %sum23 = math.fma %xv23, %wv23, %acc23 : f32
          %first23 = arith.cmpi eq, %column23, %zero : index
          %bsel23 = arith.select %first23, %bv, %initial : f32
          %xi24 = arith.addi %x_step, %column24 : index
          %wi24 = arith.addi %w_step, %column24 : index
          %xv24 = memref.load %x[%xi24] : memref<12800xf32>
          %wv24 = memref.load %w[%wi24] : memref<1280000xf32>
          %sum24 = math.fma %xv24, %wv24, %acc24 : f32
          %first24 = arith.cmpi eq, %column24, %zero : index
          %bsel24 = arith.select %first24, %bv, %initial : f32
          %xi25 = arith.addi %x_step, %column25 : index
          %wi25 = arith.addi %w_step, %column25 : index
          %xv25 = memref.load %x[%xi25] : memref<12800xf32>
          %wv25 = memref.load %w[%wi25] : memref<1280000xf32>
          %sum25 = math.fma %xv25, %wv25, %acc25 : f32
          %first25 = arith.cmpi eq, %column25, %zero : index
          %bsel25 = arith.select %first25, %bv, %initial : f32
          %xi26 = arith.addi %x_step, %column26 : index
          %wi26 = arith.addi %w_step, %column26 : index
          %xv26 = memref.load %x[%xi26] : memref<12800xf32>
          %wv26 = memref.load %w[%wi26] : memref<1280000xf32>
          %sum26 = math.fma %xv26, %wv26, %acc26 : f32
          %first26 = arith.cmpi eq, %column26, %zero : index
          %bsel26 = arith.select %first26, %bv, %initial : f32
          %xi27 = arith.addi %x_step, %column27 : index
          %wi27 = arith.addi %w_step, %column27 : index
          %xv27 = memref.load %x[%xi27] : memref<12800xf32>
          %wv27 = memref.load %w[%wi27] : memref<1280000xf32>
          %sum27 = math.fma %xv27, %wv27, %acc27 : f32
          %first27 = arith.cmpi eq, %column27, %zero : index
          %bsel27 = arith.select %first27, %bv, %initial : f32
          %xi28 = arith.addi %x_step, %column28 : index
          %wi28 = arith.addi %w_step, %column28 : index
          %xv28 = memref.load %x[%xi28] : memref<12800xf32>
          %wv28 = memref.load %w[%wi28] : memref<1280000xf32>
          %sum28 = math.fma %xv28, %wv28, %acc28 : f32
          %first28 = arith.cmpi eq, %column28, %zero : index
          %bsel28 = arith.select %first28, %bv, %initial : f32
          %xi29 = arith.addi %x_step, %column29 : index
          %wi29 = arith.addi %w_step, %column29 : index
          %xv29 = memref.load %x[%xi29] : memref<12800xf32>
          %wv29 = memref.load %w[%wi29] : memref<1280000xf32>
          %sum29 = math.fma %xv29, %wv29, %acc29 : f32
          %first29 = arith.cmpi eq, %column29, %zero : index
          %bsel29 = arith.select %first29, %bv, %initial : f32
          %xi30 = arith.addi %x_step, %column30 : index
          %wi30 = arith.addi %w_step, %column30 : index
          %xv30 = memref.load %x[%xi30] : memref<12800xf32>
          %wv30 = memref.load %w[%wi30] : memref<1280000xf32>
          %sum30 = math.fma %xv30, %wv30, %acc30 : f32
          %first30 = arith.cmpi eq, %column30, %zero : index
          %bsel30 = arith.select %first30, %bv, %initial : f32
          %xi31 = arith.addi %x_step, %column31 : index
          %wi31 = arith.addi %w_step, %column31 : index
          %xv31 = memref.load %x[%xi31] : memref<12800xf32>
          %wv31 = memref.load %w[%wi31] : memref<1280000xf32>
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
