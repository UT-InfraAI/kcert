module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s116: memref<1505280xf32>, %s0: memref<9408xf32>, %s1: memref<64xf32>, %s2: memref<4096xf32>, %s3: memref<64xf32>, %s4: memref<110592xf32>, %s5: memref<192xf32>, %s6: memref<12288xf32>, %s7: memref<64xf32>, %s8: memref<18432xf32>, %s9: memref<96xf32>, %s10: memref<110592xf32>, %s11: memref<128xf32>, %s12: memref<3072xf32>, %s13: memref<16xf32>, %s14: memref<12800xf32>, %s15: memref<32xf32>, %s16: memref<6144xf32>, %s17: memref<32xf32>, %s18: memref<32768xf32>, %s19: memref<128xf32>, %s20: memref<32768xf32>, %s21: memref<128xf32>, %s22: memref<221184xf32>, %s23: memref<192xf32>, %s24: memref<8192xf32>, %s25: memref<32xf32>, %s26: memref<76800xf32>, %s27: memref<96xf32>, %s28: memref<16384xf32>, %s29: memref<64xf32>, %s30: memref<92160xf32>, %s31: memref<192xf32>, %s32: memref<46080xf32>, %s33: memref<96xf32>, %s34: memref<179712xf32>, %s35: memref<208xf32>, %s36: memref<7680xf32>, %s37: memref<16xf32>, %s38: memref<19200xf32>, %s39: memref<48xf32>, %s40: memref<30720xf32>, %s41: memref<64xf32>, %s42: memref<81920xf32>, %s43: memref<160xf32>, %s44: memref<57344xf32>, %s45: memref<112xf32>, %s46: memref<225792xf32>, %s47: memref<224xf32>, %s48: memref<12288xf32>, %s49: memref<24xf32>, %s50: memref<38400xf32>, %s51: memref<64xf32>, %s52: memref<32768xf32>, %s53: memref<64xf32>, %s54: memref<65536xf32>, %s55: memref<128xf32>, %s56: memref<65536xf32>, %s57: memref<128xf32>, %s58: memref<294912xf32>, %s59: memref<256xf32>, %s60: memref<12288xf32>, %s61: memref<24xf32>, %s62: memref<38400xf32>, %s63: memref<64xf32>, %s64: memref<32768xf32>, %s65: memref<64xf32>, %s66: memref<57344xf32>, %s67: memref<112xf32>, %s68: memref<73728xf32>, %s69: memref<144xf32>, %s70: memref<373248xf32>, %s71: memref<288xf32>, %s72: memref<16384xf32>, %s73: memref<32xf32>, %s74: memref<51200xf32>, %s75: memref<64xf32>, %s76: memref<32768xf32>, %s77: memref<64xf32>, %s78: memref<135168xf32>, %s79: memref<256xf32>, %s80: memref<84480xf32>, %s81: memref<160xf32>, %s82: memref<460800xf32>, %s83: memref<320xf32>, %s84: memref<16896xf32>, %s85: memref<32xf32>, %s86: memref<102400xf32>, %s87: memref<128xf32>, %s88: memref<67584xf32>, %s89: memref<128xf32>, %s90: memref<212992xf32>, %s91: memref<256xf32>, %s92: memref<133120xf32>, %s93: memref<160xf32>, %s94: memref<460800xf32>, %s95: memref<320xf32>, %s96: memref<26624xf32>, %s97: memref<32xf32>, %s98: memref<102400xf32>, %s99: memref<128xf32>, %s100: memref<106496xf32>, %s101: memref<128xf32>, %s102: memref<319488xf32>, %s103: memref<384xf32>, %s104: memref<159744xf32>, %s105: memref<192xf32>, %s106: memref<663552xf32>, %s107: memref<384xf32>, %s108: memref<39936xf32>, %s109: memref<48xf32>, %s110: memref<153600xf32>, %s111: memref<128xf32>, %s112: memref<106496xf32>, %s113: memref<128xf32>, %s114: memref<1024000xf32>, %s115: memref<1000xf32>, %s213: memref<10000xf32>) {
    %c20070400 = arith.constant 20070400 : index
    %c10240 = arith.constant 10240 : index
    %c640 = arith.constant 640 : index
    %c8028160 = arith.constant 8028160 : index
    %c2007040 = arith.constant 2007040 : index
    %c147456 = arith.constant 147456 : index
    %c2560 = arith.constant 2560 : index
    %c6021120 = arith.constant 6021120 : index
    %c1505280 = arith.constant 1505280 : index
    %c501760 = arith.constant 501760 : index
    %c24576 = arith.constant 24576 : index
    %c1280 = arith.constant 1280 : index
    %c752640 = arith.constant 752640 : index
    %c1003520 = arith.constant 1003520 : index
    %c6144 = arith.constant 6144 : index
    %c320 = arith.constant 320 : index
    %c125440 = arith.constant 125440 : index
    %c3261440 = arith.constant 3261440 : index
    %c13312 = arith.constant 13312 : index
    %c250880 = arith.constant 250880 : index
    %c294912 = arith.constant 294912 : index
    %c102400 = arith.constant 102400 : index
    %c3763200 = arith.constant 3763200 : index
    %c940800 = arith.constant 940800 : index
    %c122880 = arith.constant 122880 : index
    %c376320 = arith.constant 376320 : index
    %c61440 = arith.constant 61440 : index
    %c188160 = arith.constant 188160 : index
    %c221184 = arith.constant 221184 : index
    %c407680 = arith.constant 407680 : index
    %c15360 = arith.constant 15360 : index
    %c31360 = arith.constant 31360 : index
    %c815360 = arith.constant 815360 : index
    %c26624 = arith.constant 26624 : index
    %c94080 = arith.constant 94080 : index
    %c131072 = arith.constant 131072 : index
    %c313600 = arith.constant 313600 : index
    %c65536 = arith.constant 65536 : index
    %c219520 = arith.constant 219520 : index
    %c262144 = arith.constant 262144 : index
    %c439040 = arith.constant 439040 : index
    %c16384 = arith.constant 16384 : index
    %c47040 = arith.constant 47040 : index
    %c1191680 = arith.constant 1191680 : index
    %c38912 = arith.constant 38912 : index
    %c282240 = arith.constant 282240 : index
    %c2571520 = arith.constant 2571520 : index
    %c503808 = arith.constant 503808 : index
    %c3840 = arith.constant 3840 : index
    %c564480 = arith.constant 564480 : index
    %c62720 = arith.constant 62720 : index
    %c1034880 = arith.constant 1034880 : index
    %c1066240 = arith.constant 1066240 : index
    %c139264 = arith.constant 139264 : index
    %c552960 = arith.constant 552960 : index
    %c627200 = arith.constant 627200 : index
    %c17408 = arith.constant 17408 : index
    %c69632 = arith.constant 69632 : index
    %c1630720 = arith.constant 1630720 : index
    %c212992 = arith.constant 212992 : index
    %c78400 = arith.constant 78400 : index
    %c156800 = arith.constant 156800 : index
    %c15680 = arith.constant 15680 : index
    %c53248 = arith.constant 53248 : index
    %c23520 = arith.constant 23520 : index
    %c595840 = arith.constant 595840 : index
    %c155648 = arith.constant 155648 : index
    %c10 = arith.constant 10 : index
    %ws_stem_im2col_20070400_s0 = memref.alloc() : memref<20070400xf32>
    %ws_stem_wpad_10240_s0 = memref.alloc() : memref<10240xf32>
    %ws_stem_prebias_8028160_s0 = memref.alloc() : memref<8028160xf32>
    %s117 = memref.alloc() : memref<8028160xf32>
    %s118 = memref.alloc() : memref<8028160xf32>
    %s119 = memref.alloc() : memref<2007040xf32>
    %s121 = memref.alloc() : memref<2007040xf32>
    %s122 = memref.alloc() : memref<2007040xf32>
    %ws_conv_nhwc_krsc_147456_s5 = memref.alloc() : memref<147456xf32>
    %ws_conv_nhwc_prebias_8028160_s5 = memref.alloc() : memref<8028160xf32>
    %s123 = memref.alloc() : memref<6021120xf32>
    %s124 = memref.alloc() : memref<6021120xf32>
    %s125 = memref.alloc() : memref<1505280xf32>
    %ws_conv_nhwc_prebias_501760_s8 = memref.alloc() : memref<501760xf32>
    %s127 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_krsc_24576_s9 = memref.alloc() : memref<24576xf32>
    %ws_conv_nhwc_prebias_1003520_s9 = memref.alloc() : memref<1003520xf32>
    %s128 = memref.alloc() : memref<752640xf32>
    %ws_conv_nhwc_krsc_110592_s10 = memref.alloc() : memref<110592xf32>
    %ws_conv_nhwc_prebias_1003520_s10 = memref.alloc() : memref<1003520xf32>
    %s129 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_krsc_6144_s11 = memref.alloc() : memref<6144xf32>
    %ws_conv_nhwc_prebias_250880_s11 = memref.alloc() : memref<250880xf32>
    %s130 = memref.alloc() : memref<125440xf32>
    %ws_conv_nhwc_im2col_p32_3261440_s12 = memref.alloc() : memref<3261440xf32>
    %ws_conv_nhwc_krsc_p32_13312_s12 = memref.alloc() : memref<13312xf32>
    %ws_conv_nhwc_gemm_out_250880_s12 = memref.alloc() : memref<250880xf32>
    %s131 = memref.alloc() : memref<250880xf32>
    %s132 = memref.alloc() : memref<1505280xf32>
    %ws_conv_nhwc_prebias_250880_s14 = memref.alloc() : memref<250880xf32>
    %s134 = memref.alloc() : memref<250880xf32>
    %s135 = memref.alloc() : memref<2007040xf32>
    %ws_conv_nhwc_prebias_1003520_s16 = memref.alloc() : memref<1003520xf32>
    %s136 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_prebias_1003520_s17 = memref.alloc() : memref<1003520xf32>
    %s137 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_krsc_294912_s18 = memref.alloc() : memref<294912xf32>
    %ws_conv_nhwc_prebias_2007040_s18 = memref.alloc() : memref<2007040xf32>
    %s138 = memref.alloc() : memref<1505280xf32>
    %ws_conv_nhwc_prebias_250880_s19 = memref.alloc() : memref<250880xf32>
    %s139 = memref.alloc() : memref<250880xf32>
    %ws_conv_nhwc_krsc_102400_s20 = memref.alloc() : memref<102400xf32>
    %ws_conv_nhwc_prebias_1003520_s20 = memref.alloc() : memref<1003520xf32>
    %s140 = memref.alloc() : memref<752640xf32>
    %s141 = memref.alloc() : memref<2007040xf32>
    %ws_conv_nhwc_prebias_501760_s22 = memref.alloc() : memref<501760xf32>
    %s143 = memref.alloc() : memref<501760xf32>
    %s144 = memref.alloc() : memref<3763200xf32>
    %s145 = memref.alloc() : memref<940800xf32>
    %ws_conv_nhwc_krsc_122880_s25 = memref.alloc() : memref<122880xf32>
    %ws_conv_nhwc_prebias_501760_s25 = memref.alloc() : memref<501760xf32>
    %s147 = memref.alloc() : memref<376320xf32>
    %ws_conv_nhwc_krsc_61440_s26 = memref.alloc() : memref<61440xf32>
    %ws_conv_nhwc_prebias_250880_s26 = memref.alloc() : memref<250880xf32>
    %s148 = memref.alloc() : memref<188160xf32>
    %ws_conv_nhwc_krsc_221184_s27 = memref.alloc() : memref<221184xf32>
    %ws_conv_nhwc_prebias_501760_s27 = memref.alloc() : memref<501760xf32>
    %s149 = memref.alloc() : memref<407680xf32>
    %ws_conv_nhwc_krsc_15360_s28 = memref.alloc() : memref<15360xf32>
    %ws_conv_nhwc_prebias_62720_s28 = memref.alloc() : memref<62720xf32>
    %s150 = memref.alloc() : memref<31360xf32>
    %ws_conv_nhwc_im2col_p32_815360_s29 = memref.alloc() : memref<815360xf32>
    %ws_conv_nhwc_krsc_p32_26624_s29 = memref.alloc() : memref<26624xf32>
    %ws_conv_nhwc_gemm_out_125440_s29 = memref.alloc() : memref<125440xf32>
    %s151 = memref.alloc() : memref<94080xf32>
    %s152 = memref.alloc() : memref<940800xf32>
    %ws_conv_nhwc_prebias_125440_s31 = memref.alloc() : memref<125440xf32>
    %s154 = memref.alloc() : memref<125440xf32>
    %s155 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_krsc_131072_s33 = memref.alloc() : memref<131072xf32>
    %ws_conv_nhwc_prebias_501760_s33 = memref.alloc() : memref<501760xf32>
    %s156 = memref.alloc() : memref<313600xf32>
    %ws_conv_nhwc_krsc_65536_s34 = memref.alloc() : memref<65536xf32>
    %ws_conv_nhwc_prebias_250880_s34 = memref.alloc() : memref<250880xf32>
    %s157 = memref.alloc() : memref<219520xf32>
    %ws_conv_nhwc_im2col_p32_2007040_s35 = memref.alloc() : memref<2007040xf32>
    %ws_conv_nhwc_krsc_p32_262144_s35 = memref.alloc() : memref<262144xf32>
    %ws_conv_nhwc_gemm_out_501760_s35 = memref.alloc() : memref<501760xf32>
    %s158 = memref.alloc() : memref<439040xf32>
    %ws_conv_nhwc_krsc_16384_s36 = memref.alloc() : memref<16384xf32>
    %ws_conv_nhwc_prebias_62720_s36 = memref.alloc() : memref<62720xf32>
    %s159 = memref.alloc() : memref<47040xf32>
    %ws_conv_nhwc_im2col_p32_1191680_s37 = memref.alloc() : memref<1191680xf32>
    %ws_conv_nhwc_krsc_p32_38912_s37 = memref.alloc() : memref<38912xf32>
    %ws_conv_nhwc_gemm_out_125440_s37 = memref.alloc() : memref<125440xf32>
    %s160 = memref.alloc() : memref<125440xf32>
    %s161 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_prebias_125440_s39 = memref.alloc() : memref<125440xf32>
    %s163 = memref.alloc() : memref<125440xf32>
    %s164 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_prebias_250880_s41 = memref.alloc() : memref<250880xf32>
    %s165 = memref.alloc() : memref<250880xf32>
    %ws_conv_nhwc_prebias_250880_s42 = memref.alloc() : memref<250880xf32>
    %s166 = memref.alloc() : memref<250880xf32>
    %ws_conv_nhwc_krsc_294912_s43 = memref.alloc() : memref<294912xf32>
    %ws_conv_nhwc_prebias_501760_s43 = memref.alloc() : memref<501760xf32>
    %s167 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_krsc_16384_s44 = memref.alloc() : memref<16384xf32>
    %ws_conv_nhwc_prebias_62720_s44 = memref.alloc() : memref<62720xf32>
    %s168 = memref.alloc() : memref<47040xf32>
    %ws_conv_nhwc_im2col_p32_1191680_s45 = memref.alloc() : memref<1191680xf32>
    %ws_conv_nhwc_krsc_p32_38912_s45 = memref.alloc() : memref<38912xf32>
    %ws_conv_nhwc_gemm_out_125440_s45 = memref.alloc() : memref<125440xf32>
    %s169 = memref.alloc() : memref<125440xf32>
    %s170 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_prebias_125440_s47 = memref.alloc() : memref<125440xf32>
    %s172 = memref.alloc() : memref<125440xf32>
    %s173 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_krsc_65536_s49 = memref.alloc() : memref<65536xf32>
    %ws_conv_nhwc_prebias_250880_s49 = memref.alloc() : memref<250880xf32>
    %s174 = memref.alloc() : memref<219520xf32>
    %ws_conv_nhwc_krsc_131072_s50 = memref.alloc() : memref<131072xf32>
    %ws_conv_nhwc_prebias_501760_s50 = memref.alloc() : memref<501760xf32>
    %s175 = memref.alloc() : memref<282240xf32>
    %ws_conv_nhwc_im2col_p32_2571520_s51 = memref.alloc() : memref<2571520xf32>
    %ws_conv_nhwc_krsc_p32_503808_s51 = memref.alloc() : memref<503808xf32>
    %ws_conv_nhwc_gemm_out_752640_s51 = memref.alloc() : memref<752640xf32>
    %s176 = memref.alloc() : memref<564480xf32>
    %ws_conv_nhwc_prebias_62720_s52 = memref.alloc() : memref<62720xf32>
    %s177 = memref.alloc() : memref<62720xf32>
    %ws_conv_nhwc_krsc_51200_s53 = memref.alloc() : memref<51200xf32>
    %ws_conv_nhwc_prebias_125440_s53 = memref.alloc() : memref<125440xf32>
    %s178 = memref.alloc() : memref<125440xf32>
    %s179 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_prebias_125440_s55 = memref.alloc() : memref<125440xf32>
    %s181 = memref.alloc() : memref<125440xf32>
    %s182 = memref.alloc() : memref<1034880xf32>
    %ws_conv_nhwc_im2col_p32_1066240_s57 = memref.alloc() : memref<1066240xf32>
    %ws_conv_nhwc_krsc_p32_139264_s57 = memref.alloc() : memref<139264xf32>
    %ws_conv_nhwc_gemm_out_501760_s57 = memref.alloc() : memref<501760xf32>
    %s183 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_im2col_p32_1066240_s58 = memref.alloc() : memref<1066240xf32>
    %ws_conv_nhwc_krsc_p32_139264_s58 = memref.alloc() : memref<139264xf32>
    %ws_conv_nhwc_gemm_out_501760_s58 = memref.alloc() : memref<501760xf32>
    %s184 = memref.alloc() : memref<313600xf32>
    %ws_conv_nhwc_krsc_552960_s59 = memref.alloc() : memref<552960xf32>
    %ws_conv_nhwc_prebias_752640_s59 = memref.alloc() : memref<752640xf32>
    %s185 = memref.alloc() : memref<627200xf32>
    %ws_conv_nhwc_im2col_p32_1066240_s60 = memref.alloc() : memref<1066240xf32>
    %ws_conv_nhwc_krsc_p32_17408_s60 = memref.alloc() : memref<17408xf32>
    %ws_conv_nhwc_gemm_out_62720_s60 = memref.alloc() : memref<62720xf32>
    %s186 = memref.alloc() : memref<62720xf32>
    %ws_conv_nhwc_krsc_102400_s61 = memref.alloc() : memref<102400xf32>
    %ws_conv_nhwc_prebias_250880_s61 = memref.alloc() : memref<250880xf32>
    %s187 = memref.alloc() : memref<250880xf32>
    %s188 = memref.alloc() : memref<1034880xf32>
    %ws_conv_nhwc_im2col_p32_1066240_s63 = memref.alloc() : memref<1066240xf32>
    %ws_conv_nhwc_krsc_p32_69632_s63 = memref.alloc() : memref<69632xf32>
    %ws_conv_nhwc_gemm_out_250880_s63 = memref.alloc() : memref<250880xf32>
    %s190 = memref.alloc() : memref<250880xf32>
    %s191 = memref.alloc() : memref<1630720xf32>
    %s192 = memref.alloc() : memref<407680xf32>
    %ws_conv_nhwc_prebias_125440_s66 = memref.alloc() : memref<125440xf32>
    %s194 = memref.alloc() : memref<125440xf32>
    %ws_conv_nhwc_krsc_212992_s67 = memref.alloc() : memref<212992xf32>
    %ws_conv_nhwc_prebias_125440_s67 = memref.alloc() : memref<125440xf32>
    %s195 = memref.alloc() : memref<78400xf32>
    %ws_conv_nhwc_krsc_552960_s68 = memref.alloc() : memref<552960xf32>
    %ws_conv_nhwc_prebias_188160_s68 = memref.alloc() : memref<188160xf32>
    %s196 = memref.alloc() : memref<156800xf32>
    %ws_conv_nhwc_prebias_15680_s69 = memref.alloc() : memref<15680xf32>
    %s197 = memref.alloc() : memref<15680xf32>
    %ws_conv_nhwc_krsc_102400_s70 = memref.alloc() : memref<102400xf32>
    %ws_conv_nhwc_prebias_62720_s70 = memref.alloc() : memref<62720xf32>
    %s198 = memref.alloc() : memref<62720xf32>
    %s199 = memref.alloc() : memref<407680xf32>
    %ws_conv_nhwc_prebias_62720_s72 = memref.alloc() : memref<62720xf32>
    %s201 = memref.alloc() : memref<62720xf32>
    %s202 = memref.alloc() : memref<407680xf32>
    %ws_conv_nhwc_prebias_188160_s74 = memref.alloc() : memref<188160xf32>
    %s203 = memref.alloc() : memref<188160xf32>
    %ws_conv_nhwc_krsc_212992_s75 = memref.alloc() : memref<212992xf32>
    %ws_conv_nhwc_prebias_125440_s75 = memref.alloc() : memref<125440xf32>
    %s204 = memref.alloc() : memref<94080xf32>
    %ws_conv_nhwc_krsc_663552_s76 = memref.alloc() : memref<663552xf32>
    %ws_conv_nhwc_prebias_188160_s76 = memref.alloc() : memref<188160xf32>
    %s205 = memref.alloc() : memref<188160xf32>
    %ws_conv_nhwc_krsc_53248_s77 = memref.alloc() : memref<53248xf32>
    %ws_conv_nhwc_prebias_31360_s77 = memref.alloc() : memref<31360xf32>
    %s206 = memref.alloc() : memref<23520xf32>
    %ws_conv_nhwc_im2col_p32_595840_s78 = memref.alloc() : memref<595840xf32>
    %ws_conv_nhwc_krsc_p32_155648_s78 = memref.alloc() : memref<155648xf32>
    %ws_conv_nhwc_gemm_out_62720_s78 = memref.alloc() : memref<62720xf32>
    %s207 = memref.alloc() : memref<62720xf32>
    %s208 = memref.alloc() : memref<407680xf32>
    %ws_conv_nhwc_prebias_62720_s80 = memref.alloc() : memref<62720xf32>
    %s210 = memref.alloc() : memref<62720xf32>
    %s211 = memref.alloc() : memref<501760xf32>
    %ws_nchw_s211_v1 = memref.alloc() : memref<501760xf32>
    %s212 = memref.alloc() : memref<10240xf32>
    %conv_nhwc_splitk_752640 = memref.alloc() : memref<752640xf32>
    %conv_nhwc_splitk_188160 = memref.alloc() : memref<188160xf32>
    %conv_nhwc_splitk_376320 = memref.alloc() : memref<376320xf32>
    %conv_nhwc_splitk_1003520 = memref.alloc() : memref<1003520xf32>
    %conv_nhwc_splitk_250880 = memref.alloc() : memref<250880xf32>
    %conv_nhwc_splitk_501760 = memref.alloc() : memref<501760xf32>
    %conv_nhwc_splitk_1003520_0 = memref.alloc() : memref<1003520xf32>
    %conv_nhwc_splitk_1003520_1 = memref.alloc() : memref<1003520xf32>
    %conv_nhwc_splitk_250880_0 = memref.alloc() : memref<250880xf32>
    %conv_nhwc_splitk_501760_0 = memref.alloc() : memref<501760xf32>
    %conv_nhwc_splitk_1003520_2 = memref.alloc() : memref<1003520xf32>
    %conv_nhwc_splitk_250880_1 = memref.alloc() : memref<250880xf32>
    %conv_nhwc_splitk_627200 = memref.alloc() : memref<627200xf32>
    %conv_nhwc_splitk_501760_1 = memref.alloc() : memref<501760xf32>
    %conv_nhwc_splitk_250880_2 = memref.alloc() : memref<250880xf32>
    %conv_nhwc_splitk_250880_3 = memref.alloc() : memref<250880xf32>
    %conv_nhwc_splitk_940800 = memref.alloc() : memref<940800xf32>
    %conv_nhwc_splitk_31360 = memref.alloc() : memref<31360xf32>
    %conv_nhwc_splitk_313600 = memref.alloc() : memref<313600xf32>
    %conv_nhwc_splitk_125440 = memref.alloc() : memref<125440xf32>
    %conv_nhwc_splitk_376320_0 = memref.alloc() : memref<376320xf32>
    %conv_nhwc_splitk_250880_4 = memref.alloc() : memref<250880xf32>
    %conv_nhwc_splitk_564480 = memref.alloc() : memref<564480xf32>
    %conv_nhwc_splitk_62720 = memref.alloc() : memref<62720xf32>
    %conv_nhwc_splitk_125440_0 = memref.alloc() : memref<125440xf32>
    %conv_nhwc_splitk_125440_1 = memref.alloc() : memref<125440xf32>
    func.call @nchw_im2col_pad32(%s116, %ws_stem_im2col_20070400_s0, %c20070400) {kcert.stage = "s0_nhwc_stem_conv_wgmma_0"} : (memref<1505280xf32>, memref<20070400xf32>, index) -> ()
    func.call @weight_pad32(%s0, %ws_stem_wpad_10240_s0, %c10240) {kcert.stage = "s0_nhwc_stem_conv_wgmma_1"} : (memref<9408xf32>, memref<10240xf32>, index) -> ()
    func.call @conv2d(%ws_stem_im2col_20070400_s0, %ws_stem_wpad_10240_s0, %ws_stem_prebias_8028160_s0, %c640) {kcert.stage = "s0_nhwc_stem_conv_wgmma_2"} : (memref<20070400xf32>, memref<10240xf32>, memref<8028160xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_stem_prebias_8028160_s0, %s1, %s117, %c8028160) {kcert.stage = "s0_nhwc_stem_conv_wgmma_3"} : (memref<8028160xf32>, memref<64xf32>, memref<8028160xf32>, index) -> ()
    func.call @tensor_op(%s117, %s118, %c8028160) {kcert.stage = "s1_relu"} : (memref<8028160xf32>, memref<8028160xf32>, index) -> ()
    func.call @nhwc_max_pool(%s118, %s119, %c2007040) {kcert.stage = "s2_nhwc_max_pool"} : (memref<8028160xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_0(%s119, %s2, %s3, %s121, %c640) {kcert.stage = "s3_nhwc_conv_wgmma"} : (memref<2007040xf32>, memref<4096xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @tensor_op_0(%s121, %s122, %c2007040) {kcert.stage = "s4_relu"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_krsc(%s4, %ws_conv_nhwc_krsc_147456_s5, %c147456) {kcert.stage = "s5_nhwc_conv_wgmma_0"} : (memref<110592xf32>, memref<147456xf32>, index) -> ()
    func.call @conv2d_1(%s122, %ws_conv_nhwc_krsc_147456_s5, %ws_conv_nhwc_prebias_8028160_s5, %c2560) {kcert.stage = "s5_nhwc_conv_wgmma_1"} : (memref<2007040xf32>, memref<147456xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_prebias_8028160_s5, %s5, %s123, %c6021120) {kcert.stage = "s5_nhwc_conv_wgmma_2"} : (memref<8028160xf32>, memref<192xf32>, memref<6021120xf32>, index) -> ()
    func.call @tensor_op_1(%s123, %s124, %c6021120) {kcert.stage = "s6_relu"} : (memref<6021120xf32>, memref<6021120xf32>, index) -> ()
    func.call @nhwc_max_pool_0(%s124, %s125, %c1505280) {kcert.stage = "s7_nhwc_max_pool"} : (memref<6021120xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d_2(%s125, %s6, %ws_conv_nhwc_prebias_501760_s8, %c640) {kcert.stage = "s8_nhwc_conv_wgmma_0"} : (memref<1505280xf32>, memref<12288xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_bias_tail_0(%ws_conv_nhwc_prebias_501760_s8, %s7, %s127, %c501760) {kcert.stage = "s8_nhwc_conv_wgmma_1"} : (memref<501760xf32>, memref<64xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_krsc_0(%s8, %ws_conv_nhwc_krsc_24576_s9, %c24576) {kcert.stage = "s9_nhwc_conv_wgmma_0"} : (memref<18432xf32>, memref<24576xf32>, index) -> ()
    func.call @conv2d_3(%s125, %ws_conv_nhwc_krsc_24576_s9, %ws_conv_nhwc_prebias_1003520_s9, %c1280) {kcert.stage = "s9_nhwc_conv_wgmma_1"} : (memref<1505280xf32>, memref<24576xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_prebias_1003520_s9, %s9, %s128, %c752640) {kcert.stage = "s9_nhwc_conv_wgmma_2"} : (memref<1003520xf32>, memref<96xf32>, memref<752640xf32>, index) -> ()
    func.call @to_krsc(%s10, %ws_conv_nhwc_krsc_110592_s10) {kcert.stage = "s10_nhwc_conv_wgmma_0"} : (memref<110592xf32>, memref<110592xf32>) -> ()
    func.call @conv2d_4(%s128, %ws_conv_nhwc_krsc_110592_s10, %ws_conv_nhwc_prebias_1003520_s10, %c1280) {kcert.stage = "s10_nhwc_conv_wgmma_1"} : (memref<752640xf32>, memref<110592xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_bias_tail_1(%ws_conv_nhwc_prebias_1003520_s10, %s11, %s129, %c1003520) {kcert.stage = "s10_nhwc_conv_wgmma_2"} : (memref<1003520xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_krsc_1(%s12, %ws_conv_nhwc_krsc_6144_s11, %c6144) {kcert.stage = "s11_nhwc_conv_wgmma_0"} : (memref<3072xf32>, memref<6144xf32>, index) -> ()
    func.call @conv2d_5(%s125, %ws_conv_nhwc_krsc_6144_s11, %ws_conv_nhwc_prebias_250880_s11, %c320) {kcert.stage = "s11_nhwc_conv_wgmma_1"} : (memref<1505280xf32>, memref<6144xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_prebias_250880_s11, %s13, %s130, %c125440) {kcert.stage = "s11_nhwc_conv_wgmma_2"} : (memref<250880xf32>, memref<16xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_im2col_pad32(%s130, %ws_conv_nhwc_im2col_p32_3261440_s12, %c3261440) {kcert.stage = "s12_nhwc_conv_wgmma_gemm_0"} : (memref<125440xf32>, memref<3261440xf32>, index) -> ()
    func.call @conv_krsc_pad32(%s14, %ws_conv_nhwc_krsc_p32_13312_s12, %c13312) {kcert.stage = "s12_nhwc_conv_wgmma_gemm_1"} : (memref<12800xf32>, memref<13312xf32>, index) -> ()
    func.call @conv2d_6(%ws_conv_nhwc_im2col_p32_3261440_s12, %ws_conv_nhwc_krsc_p32_13312_s12, %ws_conv_nhwc_gemm_out_250880_s12, %c320) {kcert.stage = "s12_nhwc_conv_wgmma_gemm_2"} : (memref<3261440xf32>, memref<13312xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_2(%ws_conv_nhwc_gemm_out_250880_s12, %s15, %s131, %c250880) {kcert.stage = "s12_nhwc_conv_wgmma_gemm_3"} : (memref<250880xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_max_pool_1(%s125, %s132, %c1505280) {kcert.stage = "s13_nhwc_max_pool"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d_5(%s132, %s16, %ws_conv_nhwc_prebias_250880_s14, %c320) {kcert.stage = "s14_nhwc_conv_wgmma_0"} : (memref<1505280xf32>, memref<6144xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_2(%ws_conv_nhwc_prebias_250880_s14, %s17, %s134, %c250880) {kcert.stage = "s14_nhwc_conv_wgmma_1"} : (memref<250880xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_cat(%s127, %s129, %s131, %s134, %s135, %c2007040) {kcert.stage = "s15_nhwc_cat"} : (memref<501760xf32>, memref<1003520xf32>, memref<250880xf32>, memref<250880xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_7(%s135, %s18, %ws_conv_nhwc_prebias_1003520_s16, %c1280) {kcert.stage = "s16_nhwc_conv_wgmma_0"} : (memref<2007040xf32>, memref<32768xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_bias_tail_1(%ws_conv_nhwc_prebias_1003520_s16, %s19, %s136, %c1003520) {kcert.stage = "s16_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_7(%s135, %s20, %ws_conv_nhwc_prebias_1003520_s17, %c1280) {kcert.stage = "s17_nhwc_conv_wgmma_0"} : (memref<2007040xf32>, memref<32768xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_bias_tail_1(%ws_conv_nhwc_prebias_1003520_s17, %s21, %s137, %c1003520) {kcert.stage = "s17_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_krsc_2(%s22, %ws_conv_nhwc_krsc_294912_s18, %c294912) {kcert.stage = "s18_nhwc_conv_wgmma_0"} : (memref<221184xf32>, memref<294912xf32>, index) -> ()
    func.call @conv2d_8(%s137, %ws_conv_nhwc_krsc_294912_s18, %ws_conv_nhwc_prebias_2007040_s18, %c2560) {kcert.stage = "s18_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<294912xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_prebias_2007040_s18, %s23, %s138, %c1505280) {kcert.stage = "s18_nhwc_conv_wgmma_2"} : (memref<2007040xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d_9(%s135, %s24, %ws_conv_nhwc_prebias_250880_s19, %c320) {kcert.stage = "s19_nhwc_conv_wgmma_0"} : (memref<2007040xf32>, memref<8192xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_2(%ws_conv_nhwc_prebias_250880_s19, %s25, %s139, %c250880) {kcert.stage = "s19_nhwc_conv_wgmma_1"} : (memref<250880xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_krsc_3(%s26, %ws_conv_nhwc_krsc_102400_s20, %c102400) {kcert.stage = "s20_nhwc_conv_wgmma_0"} : (memref<76800xf32>, memref<102400xf32>, index) -> ()
    func.call @conv2d_10(%s139, %ws_conv_nhwc_krsc_102400_s20, %ws_conv_nhwc_prebias_1003520_s20, %c1280) {kcert.stage = "s20_nhwc_conv_wgmma_1"} : (memref<250880xf32>, memref<102400xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_prebias_1003520_s20, %s27, %s140, %c752640) {kcert.stage = "s20_nhwc_conv_wgmma_2"} : (memref<1003520xf32>, memref<96xf32>, memref<752640xf32>, index) -> ()
    func.call @nhwc_max_pool_2(%s135, %s141, %c2007040) {kcert.stage = "s21_nhwc_max_pool"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_11(%s141, %s28, %ws_conv_nhwc_prebias_501760_s22, %c640) {kcert.stage = "s22_nhwc_conv_wgmma_0"} : (memref<2007040xf32>, memref<16384xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_bias_tail_0(%ws_conv_nhwc_prebias_501760_s22, %s29, %s143, %c501760) {kcert.stage = "s22_nhwc_conv_wgmma_1"} : (memref<501760xf32>, memref<64xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_cat_0(%s136, %s138, %s140, %s143, %s144, %c3763200) {kcert.stage = "s23_nhwc_cat"} : (memref<1003520xf32>, memref<1505280xf32>, memref<752640xf32>, memref<501760xf32>, memref<3763200xf32>, index) -> ()
    func.call @nhwc_max_pool_3(%s144, %s145, %c940800) {kcert.stage = "s24_nhwc_max_pool"} : (memref<3763200xf32>, memref<940800xf32>, index) -> ()
    func.call @conv_krsc_4(%s30, %ws_conv_nhwc_krsc_122880_s25, %c122880) {kcert.stage = "s25_nhwc_conv_wgmma_0"} : (memref<92160xf32>, memref<122880xf32>, index) -> ()
    func.call @conv2d_12(%s145, %ws_conv_nhwc_krsc_122880_s25, %ws_conv_nhwc_prebias_501760_s25, %c2560) {kcert.stage = "s25_nhwc_conv_wgmma_1"} : (memref<940800xf32>, memref<122880xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_prebias_501760_s25, %s31, %s147, %c376320) {kcert.stage = "s25_nhwc_conv_wgmma_2"} : (memref<501760xf32>, memref<192xf32>, memref<376320xf32>, index) -> ()
    func.call @conv_krsc_5(%s32, %ws_conv_nhwc_krsc_61440_s26, %c61440) {kcert.stage = "s26_nhwc_conv_wgmma_0"} : (memref<46080xf32>, memref<61440xf32>, index) -> ()
    func.call @conv2d_13(%s145, %ws_conv_nhwc_krsc_61440_s26, %ws_conv_nhwc_prebias_250880_s26, %c1280) {kcert.stage = "s26_nhwc_conv_wgmma_1"} : (memref<940800xf32>, memref<61440xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_prebias_250880_s26, %s33, %s148, %c188160) {kcert.stage = "s26_nhwc_conv_wgmma_2"} : (memref<250880xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_krsc_6(%s34, %ws_conv_nhwc_krsc_221184_s27, %c221184) {kcert.stage = "s27_nhwc_conv_wgmma_0"} : (memref<179712xf32>, memref<221184xf32>, index) -> ()
    func.call @conv2d_14(%s148, %ws_conv_nhwc_krsc_221184_s27, %ws_conv_nhwc_prebias_501760_s27, %c2560) {kcert.stage = "s27_nhwc_conv_wgmma_1"} : (memref<188160xf32>, memref<221184xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_prebias_501760_s27, %s35, %s149, %c407680) {kcert.stage = "s27_nhwc_conv_wgmma_2"} : (memref<501760xf32>, memref<208xf32>, memref<407680xf32>, index) -> ()
    func.call @conv_krsc_7(%s36, %ws_conv_nhwc_krsc_15360_s28, %c15360) {kcert.stage = "s28_nhwc_conv_wgmma_0"} : (memref<7680xf32>, memref<15360xf32>, index) -> ()
    func.call @conv2d_15(%s145, %ws_conv_nhwc_krsc_15360_s28, %ws_conv_nhwc_prebias_62720_s28, %c320) {kcert.stage = "s28_nhwc_conv_wgmma_1"} : (memref<940800xf32>, memref<15360xf32>, memref<62720xf32>, index) -> ()
    func.call @conv_nhwc_reduce_6(%ws_conv_nhwc_prebias_62720_s28, %s37, %s150, %c31360) {kcert.stage = "s28_nhwc_conv_wgmma_2"} : (memref<62720xf32>, memref<16xf32>, memref<31360xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_0(%s150, %ws_conv_nhwc_im2col_p32_815360_s29, %c815360) {kcert.stage = "s29_nhwc_conv_wgmma_gemm_0"} : (memref<31360xf32>, memref<815360xf32>, index) -> ()
    func.call @conv_krsc_pad32_0(%s38, %ws_conv_nhwc_krsc_p32_26624_s29, %c26624) {kcert.stage = "s29_nhwc_conv_wgmma_gemm_1"} : (memref<19200xf32>, memref<26624xf32>, index) -> ()
    func.call @conv2d_16(%ws_conv_nhwc_im2col_p32_815360_s29, %ws_conv_nhwc_krsc_p32_26624_s29, %ws_conv_nhwc_gemm_out_125440_s29, %c640) {kcert.stage = "s29_nhwc_conv_wgmma_gemm_2"} : (memref<815360xf32>, memref<26624xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_reduce_7(%ws_conv_nhwc_gemm_out_125440_s29, %s39, %s151, %c94080) {kcert.stage = "s29_nhwc_conv_wgmma_gemm_3"} : (memref<125440xf32>, memref<48xf32>, memref<94080xf32>, index) -> ()
    func.call @nhwc_max_pool_4(%s145, %s152, %c940800) {kcert.stage = "s30_nhwc_max_pool"} : (memref<940800xf32>, memref<940800xf32>, index) -> ()
    func.call @conv2d_17(%s152, %s40, %ws_conv_nhwc_prebias_125440_s31, %c640) {kcert.stage = "s31_nhwc_conv_wgmma_0"} : (memref<940800xf32>, memref<30720xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_prebias_125440_s31, %s41, %s154, %c125440) {kcert.stage = "s31_nhwc_conv_wgmma_1"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_cat_1(%s147, %s149, %s151, %s154, %s155, %c1003520) {kcert.stage = "s32_nhwc_cat"} : (memref<376320xf32>, memref<407680xf32>, memref<94080xf32>, memref<125440xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_krsc_8(%s42, %ws_conv_nhwc_krsc_131072_s33, %c131072) {kcert.stage = "s33_nhwc_conv_wgmma_0"} : (memref<81920xf32>, memref<131072xf32>, index) -> ()
    func.call @conv2d_18(%s155, %ws_conv_nhwc_krsc_131072_s33, %ws_conv_nhwc_prebias_501760_s33, %c2560) {kcert.stage = "s33_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<131072xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_reduce_8(%ws_conv_nhwc_prebias_501760_s33, %s43, %s156, %c313600) {kcert.stage = "s33_nhwc_conv_wgmma_2"} : (memref<501760xf32>, memref<160xf32>, memref<313600xf32>, index) -> ()
    func.call @conv_krsc_9(%s44, %ws_conv_nhwc_krsc_65536_s34, %c65536) {kcert.stage = "s34_nhwc_conv_wgmma_0"} : (memref<57344xf32>, memref<65536xf32>, index) -> ()
    func.call @conv2d_19(%s155, %ws_conv_nhwc_krsc_65536_s34, %ws_conv_nhwc_prebias_250880_s34, %c1280) {kcert.stage = "s34_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<65536xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_reduce_9(%ws_conv_nhwc_prebias_250880_s34, %s45, %s157, %c219520) {kcert.stage = "s34_nhwc_conv_wgmma_2"} : (memref<250880xf32>, memref<112xf32>, memref<219520xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_1(%s157, %ws_conv_nhwc_im2col_p32_2007040_s35, %c2007040) {kcert.stage = "s35_nhwc_conv_wgmma_gemm_0"} : (memref<219520xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_krsc_pad32_1(%s46, %ws_conv_nhwc_krsc_p32_262144_s35, %c262144) {kcert.stage = "s35_nhwc_conv_wgmma_gemm_1"} : (memref<225792xf32>, memref<262144xf32>, index) -> ()
    func.call @conv2d_20(%ws_conv_nhwc_im2col_p32_2007040_s35, %ws_conv_nhwc_krsc_p32_262144_s35, %ws_conv_nhwc_gemm_out_501760_s35, %c2560) {kcert.stage = "s35_nhwc_conv_wgmma_gemm_2"} : (memref<2007040xf32>, memref<262144xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_reduce_10(%ws_conv_nhwc_gemm_out_501760_s35, %s47, %s158, %c439040) {kcert.stage = "s35_nhwc_conv_wgmma_gemm_3"} : (memref<501760xf32>, memref<224xf32>, memref<439040xf32>, index) -> ()
    func.call @conv_krsc_10(%s48, %ws_conv_nhwc_krsc_16384_s36, %c16384) {kcert.stage = "s36_nhwc_conv_wgmma_0"} : (memref<12288xf32>, memref<16384xf32>, index) -> ()
    func.call @conv2d_21(%s155, %ws_conv_nhwc_krsc_16384_s36, %ws_conv_nhwc_prebias_62720_s36, %c320) {kcert.stage = "s36_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<16384xf32>, memref<62720xf32>, index) -> ()
    func.call @conv_nhwc_reduce_11(%ws_conv_nhwc_prebias_62720_s36, %s49, %s159, %c47040) {kcert.stage = "s36_nhwc_conv_wgmma_2"} : (memref<62720xf32>, memref<24xf32>, memref<47040xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_2(%s159, %ws_conv_nhwc_im2col_p32_1191680_s37, %c1191680) {kcert.stage = "s37_nhwc_conv_wgmma_gemm_0"} : (memref<47040xf32>, memref<1191680xf32>, index) -> ()
    func.call @conv_krsc_pad32_2(%s50, %ws_conv_nhwc_krsc_p32_38912_s37, %c38912) {kcert.stage = "s37_nhwc_conv_wgmma_gemm_1"} : (memref<38400xf32>, memref<38912xf32>, index) -> ()
    func.call @conv2d_22(%ws_conv_nhwc_im2col_p32_1191680_s37, %ws_conv_nhwc_krsc_p32_38912_s37, %ws_conv_nhwc_gemm_out_125440_s37, %c640) {kcert.stage = "s37_nhwc_conv_wgmma_gemm_2"} : (memref<1191680xf32>, memref<38912xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_gemm_out_125440_s37, %s51, %s160, %c125440) {kcert.stage = "s37_nhwc_conv_wgmma_gemm_3"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_max_pool_5(%s155, %s161, %c1003520) {kcert.stage = "s38_nhwc_max_pool"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_23(%s161, %s52, %ws_conv_nhwc_prebias_125440_s39, %c640) {kcert.stage = "s39_nhwc_conv_wgmma_0"} : (memref<1003520xf32>, memref<32768xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_prebias_125440_s39, %s53, %s163, %c125440) {kcert.stage = "s39_nhwc_conv_wgmma_1"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_cat_2(%s156, %s158, %s160, %s163, %s164, %c1003520) {kcert.stage = "s40_nhwc_cat"} : (memref<313600xf32>, memref<439040xf32>, memref<125440xf32>, memref<125440xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_19(%s164, %s54, %ws_conv_nhwc_prebias_250880_s41, %c1280) {kcert.stage = "s41_nhwc_conv_wgmma_0"} : (memref<1003520xf32>, memref<65536xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_4(%ws_conv_nhwc_prebias_250880_s41, %s55, %s165, %c250880) {kcert.stage = "s41_nhwc_conv_wgmma_1"} : (memref<250880xf32>, memref<128xf32>, memref<250880xf32>, index) -> ()
    func.call @conv2d_19(%s164, %s56, %ws_conv_nhwc_prebias_250880_s42, %c1280) {kcert.stage = "s42_nhwc_conv_wgmma_0"} : (memref<1003520xf32>, memref<65536xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_4(%ws_conv_nhwc_prebias_250880_s42, %s57, %s166, %c250880) {kcert.stage = "s42_nhwc_conv_wgmma_1"} : (memref<250880xf32>, memref<128xf32>, memref<250880xf32>, index) -> ()
    func.call @to_krsc_0(%s58, %ws_conv_nhwc_krsc_294912_s43) {kcert.stage = "s43_nhwc_conv_wgmma_0"} : (memref<294912xf32>, memref<294912xf32>) -> ()
    func.call @conv2d_24(%s166, %ws_conv_nhwc_krsc_294912_s43, %ws_conv_nhwc_prebias_501760_s43, %c2560) {kcert.stage = "s43_nhwc_conv_wgmma_1"} : (memref<250880xf32>, memref<294912xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_bias_tail_5(%ws_conv_nhwc_prebias_501760_s43, %s59, %s167, %c501760) {kcert.stage = "s43_nhwc_conv_wgmma_2"} : (memref<501760xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_krsc_10(%s60, %ws_conv_nhwc_krsc_16384_s44, %c16384) {kcert.stage = "s44_nhwc_conv_wgmma_0"} : (memref<12288xf32>, memref<16384xf32>, index) -> ()
    func.call @conv2d_21(%s164, %ws_conv_nhwc_krsc_16384_s44, %ws_conv_nhwc_prebias_62720_s44, %c320) {kcert.stage = "s44_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<16384xf32>, memref<62720xf32>, index) -> ()
    func.call @conv_nhwc_reduce_11(%ws_conv_nhwc_prebias_62720_s44, %s61, %s168, %c47040) {kcert.stage = "s44_nhwc_conv_wgmma_2"} : (memref<62720xf32>, memref<24xf32>, memref<47040xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_2(%s168, %ws_conv_nhwc_im2col_p32_1191680_s45, %c1191680) {kcert.stage = "s45_nhwc_conv_wgmma_gemm_0"} : (memref<47040xf32>, memref<1191680xf32>, index) -> ()
    func.call @conv_krsc_pad32_2(%s62, %ws_conv_nhwc_krsc_p32_38912_s45, %c38912) {kcert.stage = "s45_nhwc_conv_wgmma_gemm_1"} : (memref<38400xf32>, memref<38912xf32>, index) -> ()
    func.call @conv2d_22(%ws_conv_nhwc_im2col_p32_1191680_s45, %ws_conv_nhwc_krsc_p32_38912_s45, %ws_conv_nhwc_gemm_out_125440_s45, %c640) {kcert.stage = "s45_nhwc_conv_wgmma_gemm_2"} : (memref<1191680xf32>, memref<38912xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_gemm_out_125440_s45, %s63, %s169, %c125440) {kcert.stage = "s45_nhwc_conv_wgmma_gemm_3"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_max_pool_5(%s164, %s170, %c1003520) {kcert.stage = "s46_nhwc_max_pool"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_23(%s170, %s64, %ws_conv_nhwc_prebias_125440_s47, %c640) {kcert.stage = "s47_nhwc_conv_wgmma_0"} : (memref<1003520xf32>, memref<32768xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_prebias_125440_s47, %s65, %s172, %c125440) {kcert.stage = "s47_nhwc_conv_wgmma_1"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_cat_3(%s165, %s167, %s169, %s172, %s173, %c1003520) {kcert.stage = "s48_nhwc_cat"} : (memref<250880xf32>, memref<501760xf32>, memref<125440xf32>, memref<125440xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_krsc_9(%s66, %ws_conv_nhwc_krsc_65536_s49, %c65536) {kcert.stage = "s49_nhwc_conv_wgmma_0"} : (memref<57344xf32>, memref<65536xf32>, index) -> ()
    func.call @conv2d_19(%s173, %ws_conv_nhwc_krsc_65536_s49, %ws_conv_nhwc_prebias_250880_s49, %c1280) {kcert.stage = "s49_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<65536xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_reduce_9(%ws_conv_nhwc_prebias_250880_s49, %s67, %s174, %c219520) {kcert.stage = "s49_nhwc_conv_wgmma_2"} : (memref<250880xf32>, memref<112xf32>, memref<219520xf32>, index) -> ()
    func.call @conv_krsc_11(%s68, %ws_conv_nhwc_krsc_131072_s50, %c131072) {kcert.stage = "s50_nhwc_conv_wgmma_0"} : (memref<73728xf32>, memref<131072xf32>, index) -> ()
    func.call @conv2d_18(%s173, %ws_conv_nhwc_krsc_131072_s50, %ws_conv_nhwc_prebias_501760_s50, %c2560) {kcert.stage = "s50_nhwc_conv_wgmma_1"} : (memref<1003520xf32>, memref<131072xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_reduce_12(%ws_conv_nhwc_prebias_501760_s50, %s69, %s175, %c282240) {kcert.stage = "s50_nhwc_conv_wgmma_2"} : (memref<501760xf32>, memref<144xf32>, memref<282240xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_3(%s175, %ws_conv_nhwc_im2col_p32_2571520_s51, %c2571520) {kcert.stage = "s51_nhwc_conv_wgmma_gemm_0"} : (memref<282240xf32>, memref<2571520xf32>, index) -> ()
    func.call @conv_krsc_pad32_3(%s70, %ws_conv_nhwc_krsc_p32_503808_s51, %c503808) {kcert.stage = "s51_nhwc_conv_wgmma_gemm_1"} : (memref<373248xf32>, memref<503808xf32>, index) -> ()
    func.call @conv2d_25(%ws_conv_nhwc_im2col_p32_2571520_s51, %ws_conv_nhwc_krsc_p32_503808_s51, %ws_conv_nhwc_gemm_out_752640_s51, %c3840) {kcert.stage = "s51_nhwc_conv_wgmma_gemm_2"} : (memref<2571520xf32>, memref<503808xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_nhwc_reduce_13(%ws_conv_nhwc_gemm_out_752640_s51, %s71, %s176, %c564480) {kcert.stage = "s51_nhwc_conv_wgmma_gemm_3"} : (memref<752640xf32>, memref<288xf32>, memref<564480xf32>, index) -> ()
    func.call @conv2d_21(%s173, %s72, %ws_conv_nhwc_prebias_62720_s52, %c320) {kcert.stage = "s52_nhwc_conv_wgmma_0"} : (memref<1003520xf32>, memref<16384xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_bias_tail_6(%ws_conv_nhwc_prebias_62720_s52, %s73, %s177, %c62720) {kcert.stage = "s52_nhwc_conv_wgmma_1"} : (memref<62720xf32>, memref<32xf32>, memref<62720xf32>, index) -> ()
    func.call @to_krsc_1(%s74, %ws_conv_nhwc_krsc_51200_s53) {kcert.stage = "s53_nhwc_conv_wgmma_0"} : (memref<51200xf32>, memref<51200xf32>) -> ()
    func.call @conv2d_26(%s177, %ws_conv_nhwc_krsc_51200_s53, %ws_conv_nhwc_prebias_125440_s53, %c640) {kcert.stage = "s53_nhwc_conv_wgmma_1"} : (memref<62720xf32>, memref<51200xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_prebias_125440_s53, %s75, %s178, %c125440) {kcert.stage = "s53_nhwc_conv_wgmma_2"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_max_pool_5(%s173, %s179, %c1003520) {kcert.stage = "s54_nhwc_max_pool"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_23(%s179, %s76, %ws_conv_nhwc_prebias_125440_s55, %c640) {kcert.stage = "s55_nhwc_conv_wgmma_0"} : (memref<1003520xf32>, memref<32768xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_3(%ws_conv_nhwc_prebias_125440_s55, %s77, %s181, %c125440) {kcert.stage = "s55_nhwc_conv_wgmma_1"} : (memref<125440xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_cat_4(%s174, %s176, %s178, %s181, %s182, %c1034880) {kcert.stage = "s56_nhwc_cat"} : (memref<219520xf32>, memref<564480xf32>, memref<125440xf32>, memref<125440xf32>, memref<1034880xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_4(%s182, %ws_conv_nhwc_im2col_p32_1066240_s57, %c1066240) {kcert.stage = "s57_nhwc_conv_wgmma_gemm_0"} : (memref<1034880xf32>, memref<1066240xf32>, index) -> ()
    func.call @conv_krsc_pad32_4(%s78, %ws_conv_nhwc_krsc_p32_139264_s57, %c139264) {kcert.stage = "s57_nhwc_conv_wgmma_gemm_1"} : (memref<135168xf32>, memref<139264xf32>, index) -> ()
    func.call @conv2d_27(%ws_conv_nhwc_im2col_p32_1066240_s57, %ws_conv_nhwc_krsc_p32_139264_s57, %ws_conv_nhwc_gemm_out_501760_s57, %c2560) {kcert.stage = "s57_nhwc_conv_wgmma_gemm_2"} : (memref<1066240xf32>, memref<139264xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_bias_tail_5(%ws_conv_nhwc_gemm_out_501760_s57, %s79, %s183, %c501760) {kcert.stage = "s57_nhwc_conv_wgmma_gemm_3"} : (memref<501760xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_4(%s182, %ws_conv_nhwc_im2col_p32_1066240_s58, %c1066240) {kcert.stage = "s58_nhwc_conv_wgmma_gemm_0"} : (memref<1034880xf32>, memref<1066240xf32>, index) -> ()
    func.call @conv_krsc_pad32_5(%s80, %ws_conv_nhwc_krsc_p32_139264_s58, %c139264) {kcert.stage = "s58_nhwc_conv_wgmma_gemm_1"} : (memref<84480xf32>, memref<139264xf32>, index) -> ()
    func.call @conv2d_27(%ws_conv_nhwc_im2col_p32_1066240_s58, %ws_conv_nhwc_krsc_p32_139264_s58, %ws_conv_nhwc_gemm_out_501760_s58, %c2560) {kcert.stage = "s58_nhwc_conv_wgmma_gemm_2"} : (memref<1066240xf32>, memref<139264xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_reduce_8(%ws_conv_nhwc_gemm_out_501760_s58, %s81, %s184, %c313600) {kcert.stage = "s58_nhwc_conv_wgmma_gemm_3"} : (memref<501760xf32>, memref<160xf32>, memref<313600xf32>, index) -> ()
    func.call @conv_krsc_12(%s82, %ws_conv_nhwc_krsc_552960_s59, %c552960) {kcert.stage = "s59_nhwc_conv_wgmma_0"} : (memref<460800xf32>, memref<552960xf32>, index) -> ()
    func.call @conv2d_28(%s184, %ws_conv_nhwc_krsc_552960_s59, %ws_conv_nhwc_prebias_752640_s59, %c3840) {kcert.stage = "s59_nhwc_conv_wgmma_1"} : (memref<313600xf32>, memref<552960xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_nhwc_reduce_14(%ws_conv_nhwc_prebias_752640_s59, %s83, %s185, %c627200) {kcert.stage = "s59_nhwc_conv_wgmma_2"} : (memref<752640xf32>, memref<320xf32>, memref<627200xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_4(%s182, %ws_conv_nhwc_im2col_p32_1066240_s60, %c1066240) {kcert.stage = "s60_nhwc_conv_wgmma_gemm_0"} : (memref<1034880xf32>, memref<1066240xf32>, index) -> ()
    func.call @conv_krsc_pad32_6(%s84, %ws_conv_nhwc_krsc_p32_17408_s60, %c17408) {kcert.stage = "s60_nhwc_conv_wgmma_gemm_1"} : (memref<16896xf32>, memref<17408xf32>, index) -> ()
    func.call @conv2d_29(%ws_conv_nhwc_im2col_p32_1066240_s60, %ws_conv_nhwc_krsc_p32_17408_s60, %ws_conv_nhwc_gemm_out_62720_s60, %c320) {kcert.stage = "s60_nhwc_conv_wgmma_gemm_2"} : (memref<1066240xf32>, memref<17408xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_bias_tail_6(%ws_conv_nhwc_gemm_out_62720_s60, %s85, %s186, %c62720) {kcert.stage = "s60_nhwc_conv_wgmma_gemm_3"} : (memref<62720xf32>, memref<32xf32>, memref<62720xf32>, index) -> ()
    func.call @to_krsc_2(%s86, %ws_conv_nhwc_krsc_102400_s61) {kcert.stage = "s61_nhwc_conv_wgmma_0"} : (memref<102400xf32>, memref<102400xf32>) -> ()
    func.call @conv2d_30(%s186, %ws_conv_nhwc_krsc_102400_s61, %ws_conv_nhwc_prebias_250880_s61, %c1280) {kcert.stage = "s61_nhwc_conv_wgmma_1"} : (memref<62720xf32>, memref<102400xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_4(%ws_conv_nhwc_prebias_250880_s61, %s87, %s187, %c250880) {kcert.stage = "s61_nhwc_conv_wgmma_2"} : (memref<250880xf32>, memref<128xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_max_pool_6(%s182, %s188, %c1034880) {kcert.stage = "s62_nhwc_max_pool"} : (memref<1034880xf32>, memref<1034880xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_4(%s188, %ws_conv_nhwc_im2col_p32_1066240_s63, %c1066240) {kcert.stage = "s63_nhwc_conv_wgmma_gemm_0"} : (memref<1034880xf32>, memref<1066240xf32>, index) -> ()
    func.call @conv_krsc_pad32_7(%s88, %ws_conv_nhwc_krsc_p32_69632_s63, %c69632) {kcert.stage = "s63_nhwc_conv_wgmma_gemm_1"} : (memref<67584xf32>, memref<69632xf32>, index) -> ()
    func.call @conv2d_31(%ws_conv_nhwc_im2col_p32_1066240_s63, %ws_conv_nhwc_krsc_p32_69632_s63, %ws_conv_nhwc_gemm_out_250880_s63, %c1280) {kcert.stage = "s63_nhwc_conv_wgmma_gemm_2"} : (memref<1066240xf32>, memref<69632xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_bias_tail_4(%ws_conv_nhwc_gemm_out_250880_s63, %s89, %s190, %c250880) {kcert.stage = "s63_nhwc_conv_wgmma_gemm_3"} : (memref<250880xf32>, memref<128xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_cat_5(%s183, %s185, %s187, %s190, %s191, %c1630720) {kcert.stage = "s64_nhwc_cat"} : (memref<501760xf32>, memref<627200xf32>, memref<250880xf32>, memref<250880xf32>, memref<1630720xf32>, index) -> ()
    func.call @nhwc_max_pool_7(%s191, %s192, %c407680) {kcert.stage = "s65_nhwc_max_pool"} : (memref<1630720xf32>, memref<407680xf32>, index) -> ()
    func.call @conv2d_32(%s192, %s90, %ws_conv_nhwc_prebias_125440_s66, %c2560) {kcert.stage = "s66_nhwc_conv_wgmma_0"} : (memref<407680xf32>, memref<212992xf32>, memref<125440xf32>, index) -> ()
    func.call @nhwc_bias_tail_7(%ws_conv_nhwc_prebias_125440_s66, %s91, %s194, %c125440) {kcert.stage = "s66_nhwc_conv_wgmma_1"} : (memref<125440xf32>, memref<256xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_krsc_13(%s92, %ws_conv_nhwc_krsc_212992_s67, %c212992) {kcert.stage = "s67_nhwc_conv_wgmma_0"} : (memref<133120xf32>, memref<212992xf32>, index) -> ()
    func.call @conv2d_32(%s192, %ws_conv_nhwc_krsc_212992_s67, %ws_conv_nhwc_prebias_125440_s67, %c2560) {kcert.stage = "s67_nhwc_conv_wgmma_1"} : (memref<407680xf32>, memref<212992xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_reduce_15(%ws_conv_nhwc_prebias_125440_s67, %s93, %s195, %c78400) {kcert.stage = "s67_nhwc_conv_wgmma_2"} : (memref<125440xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @conv_krsc_12(%s94, %ws_conv_nhwc_krsc_552960_s68, %c552960) {kcert.stage = "s68_nhwc_conv_wgmma_0"} : (memref<460800xf32>, memref<552960xf32>, index) -> ()
    func.call @conv2d_33(%s195, %ws_conv_nhwc_krsc_552960_s68, %ws_conv_nhwc_prebias_188160_s68, %c3840) {kcert.stage = "s68_nhwc_conv_wgmma_1"} : (memref<78400xf32>, memref<552960xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_nhwc_reduce_16(%ws_conv_nhwc_prebias_188160_s68, %s95, %s196, %c156800) {kcert.stage = "s68_nhwc_conv_wgmma_2"} : (memref<188160xf32>, memref<320xf32>, memref<156800xf32>, index) -> ()
    func.call @conv2d_34(%s192, %s96, %ws_conv_nhwc_prebias_15680_s69, %c320) {kcert.stage = "s69_nhwc_conv_wgmma_0"} : (memref<407680xf32>, memref<26624xf32>, memref<15680xf32>, index) -> ()
    func.call @nhwc_bias_tail_8(%ws_conv_nhwc_prebias_15680_s69, %s97, %s197, %c15680) {kcert.stage = "s69_nhwc_conv_wgmma_1"} : (memref<15680xf32>, memref<32xf32>, memref<15680xf32>, index) -> ()
    func.call @to_krsc_2(%s98, %ws_conv_nhwc_krsc_102400_s70) {kcert.stage = "s70_nhwc_conv_wgmma_0"} : (memref<102400xf32>, memref<102400xf32>) -> ()
    func.call @conv2d_35(%s197, %ws_conv_nhwc_krsc_102400_s70, %ws_conv_nhwc_prebias_62720_s70, %c1280) {kcert.stage = "s70_nhwc_conv_wgmma_1"} : (memref<15680xf32>, memref<102400xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_bias_tail_9(%ws_conv_nhwc_prebias_62720_s70, %s99, %s198, %c62720) {kcert.stage = "s70_nhwc_conv_wgmma_2"} : (memref<62720xf32>, memref<128xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_max_pool_8(%s192, %s199, %c407680) {kcert.stage = "s71_nhwc_max_pool"} : (memref<407680xf32>, memref<407680xf32>, index) -> ()
    func.call @conv2d_36(%s199, %s100, %ws_conv_nhwc_prebias_62720_s72, %c1280) {kcert.stage = "s72_nhwc_conv_wgmma_0"} : (memref<407680xf32>, memref<106496xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_bias_tail_9(%ws_conv_nhwc_prebias_62720_s72, %s101, %s201, %c62720) {kcert.stage = "s72_nhwc_conv_wgmma_1"} : (memref<62720xf32>, memref<128xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_cat_6(%s194, %s196, %s198, %s201, %s202, %c407680) {kcert.stage = "s73_nhwc_cat"} : (memref<125440xf32>, memref<156800xf32>, memref<62720xf32>, memref<62720xf32>, memref<407680xf32>, index) -> ()
    func.call @conv2d_37(%s202, %s102, %ws_conv_nhwc_prebias_188160_s74, %c3840) {kcert.stage = "s74_nhwc_conv_wgmma_0"} : (memref<407680xf32>, memref<319488xf32>, memref<188160xf32>, index) -> ()
    func.call @nhwc_bias_tail_10(%ws_conv_nhwc_prebias_188160_s74, %s103, %s203, %c188160) {kcert.stage = "s74_nhwc_conv_wgmma_1"} : (memref<188160xf32>, memref<384xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_krsc_14(%s104, %ws_conv_nhwc_krsc_212992_s75, %c212992) {kcert.stage = "s75_nhwc_conv_wgmma_0"} : (memref<159744xf32>, memref<212992xf32>, index) -> ()
    func.call @conv2d_32(%s202, %ws_conv_nhwc_krsc_212992_s75, %ws_conv_nhwc_prebias_125440_s75, %c2560) {kcert.stage = "s75_nhwc_conv_wgmma_1"} : (memref<407680xf32>, memref<212992xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_reduce_17(%ws_conv_nhwc_prebias_125440_s75, %s105, %s204, %c94080) {kcert.stage = "s75_nhwc_conv_wgmma_2"} : (memref<125440xf32>, memref<192xf32>, memref<94080xf32>, index) -> ()
    func.call @to_krsc_3(%s106, %ws_conv_nhwc_krsc_663552_s76) {kcert.stage = "s76_nhwc_conv_wgmma_0"} : (memref<663552xf32>, memref<663552xf32>) -> ()
    func.call @conv2d_38(%s204, %ws_conv_nhwc_krsc_663552_s76, %ws_conv_nhwc_prebias_188160_s76, %c3840) {kcert.stage = "s76_nhwc_conv_wgmma_1"} : (memref<94080xf32>, memref<663552xf32>, memref<188160xf32>, index) -> ()
    func.call @nhwc_bias_tail_10(%ws_conv_nhwc_prebias_188160_s76, %s107, %s205, %c188160) {kcert.stage = "s76_nhwc_conv_wgmma_2"} : (memref<188160xf32>, memref<384xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_krsc_15(%s108, %ws_conv_nhwc_krsc_53248_s77, %c53248) {kcert.stage = "s77_nhwc_conv_wgmma_0"} : (memref<39936xf32>, memref<53248xf32>, index) -> ()
    func.call @conv2d_39(%s202, %ws_conv_nhwc_krsc_53248_s77, %ws_conv_nhwc_prebias_31360_s77, %c640) {kcert.stage = "s77_nhwc_conv_wgmma_1"} : (memref<407680xf32>, memref<53248xf32>, memref<31360xf32>, index) -> ()
    func.call @conv_nhwc_reduce_18(%ws_conv_nhwc_prebias_31360_s77, %s109, %s206, %c23520) {kcert.stage = "s77_nhwc_conv_wgmma_2"} : (memref<31360xf32>, memref<48xf32>, memref<23520xf32>, index) -> ()
    func.call @nhwc_im2col_pad32_5(%s206, %ws_conv_nhwc_im2col_p32_595840_s78, %c595840) {kcert.stage = "s78_nhwc_conv_wgmma_gemm_0"} : (memref<23520xf32>, memref<595840xf32>, index) -> ()
    func.call @conv_krsc_pad32_8(%s110, %ws_conv_nhwc_krsc_p32_155648_s78, %c155648) {kcert.stage = "s78_nhwc_conv_wgmma_gemm_1"} : (memref<153600xf32>, memref<155648xf32>, index) -> ()
    func.call @conv2d_40(%ws_conv_nhwc_im2col_p32_595840_s78, %ws_conv_nhwc_krsc_p32_155648_s78, %ws_conv_nhwc_gemm_out_62720_s78, %c1280) {kcert.stage = "s78_nhwc_conv_wgmma_gemm_2"} : (memref<595840xf32>, memref<155648xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_bias_tail_9(%ws_conv_nhwc_gemm_out_62720_s78, %s111, %s207, %c62720) {kcert.stage = "s78_nhwc_conv_wgmma_gemm_3"} : (memref<62720xf32>, memref<128xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_max_pool_8(%s202, %s208, %c407680) {kcert.stage = "s79_nhwc_max_pool"} : (memref<407680xf32>, memref<407680xf32>, index) -> ()
    func.call @conv2d_36(%s208, %s112, %ws_conv_nhwc_prebias_62720_s80, %c1280) {kcert.stage = "s80_nhwc_conv_wgmma_0"} : (memref<407680xf32>, memref<106496xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_bias_tail_9(%ws_conv_nhwc_prebias_62720_s80, %s113, %s210, %c62720) {kcert.stage = "s80_nhwc_conv_wgmma_1"} : (memref<62720xf32>, memref<128xf32>, memref<62720xf32>, index) -> ()
    func.call @nhwc_cat_7(%s203, %s205, %s207, %s210, %s211, %c501760) {kcert.stage = "s81_nhwc_cat"} : (memref<188160xf32>, memref<188160xf32>, memref<62720xf32>, memref<62720xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s211, %ws_nchw_s211_v1, %c501760) {kcert.stage = "s82_archived_pool_0"} : (memref<501760xf32>, memref<501760xf32>, index) -> ()
    func.call @pool(%ws_nchw_s211_v1, %s212, %c10) {kcert.stage = "s82_archived_pool_1"} : (memref<501760xf32>, memref<10240xf32>, index) -> ()
    func.call @gemm_warp(%s212, %s114, %s115, %s213, %c10) {kcert.stage = "s83_archived_gemm_warp"} : (memref<10240xf32>, memref<1024000xf32>, memref<1000xf32>, memref<10000xf32>, index) -> ()
    return
  }

  func.func @nchw_im2col_pad32(%x: memref<1505280xf32>, %col: memref<20070400xf32>, %count: index) {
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
      %ld = memref.load %x[%addr] : memref<1505280xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<20070400xf32>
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
      %k_ok = arith.cmpi ult, %k, %c147 : index
      %kc = arith.remui %k, %c147 : index
      %ob = arith.muli %o, %c147 : index
      %addr = arith.addi %ob, %kc : index
      %ld = memref.load %w[%addr] : memref<9408xf32>
      %v = arith.select %k_ok, %ld, %f00000000 : f32
      memref.store %v, %wp[%i] : memref<10240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<20070400xf32>, %weight: memref<10240xf32>, %output: memref<8028160xf32>, %rows: index) {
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
    %store_capacity = arith.constant 8028160 : index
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
          %x = memref.load %input[%address] : memref<20070400xf32>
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
          memref.store %stored, %output[%store_address] : memref<8028160xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail(%src: memref<8028160xf32>, %bias: memref<64xf32>, %dst: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<8028160xf32>
      %b = memref.load %bias[%c] : memref<64xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<8028160xf32>, %buf1: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<8028160xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      memref.store %r, %buf1[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool(%x: memref<8028160xf32>, %out: memref<2007040xf32>, %count: index) {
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
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<8028160xf32>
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
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<8028160xf32>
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
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<8028160xf32>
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
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<8028160xf32>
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
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<8028160xf32>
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
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<8028160xf32>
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
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<8028160xf32>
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
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<8028160xf32>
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
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<8028160xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<2007040xf32>, %weight: memref<4096xf32>, %conv_bias: memref<64xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 64 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 3584 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 2007040 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4096xf32>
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
        %bv = memref.load %conv_bias[%channel] : memref<64xf32>
        %biased = arith.addf %sum, %bv : f32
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
          memref.store %biased, %output[%store_address] : memref<2007040xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<2007040xf32>, %buf1: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2007040xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      memref.store %r, %buf1[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc(%w: memref<110592xf32>, %out: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c9 = arith.constant 9 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c64 : index
      %r = arith.divui %j, %c64 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %live = arith.cmpi ult, %o, %c192 : index
      %oo = arith.remui %o, %c192 : index
      %oi = arith.muli %oo, %c64 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<110592xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<2007040xf32>, %weight: memref<147456xf32>, %output: memref<8028160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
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
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 8028160 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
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
          memref.store %stored, %output[%store_address] : memref<8028160xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<8028160xf32>, %bias: memref<192xf32>, %out: memref<6021120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c192 : index
      %pix = arith.divui %i, %c192 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<8028160xf32>
      %bv = memref.load %bias[%c] : memref<192xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<6021120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<6021120xf32>, %buf1: memref<6021120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<6021120xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      memref.store %r, %buf1[%i] : memref<6021120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_0(%x: memref<6021120xf32>, %out: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c28 = arith.constant 28 : index
    %c56 = arith.constant 56 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c192 : index
      %pix = arith.divui %i, %c192 : index
      %ox = arith.remui %pix, %c28 : index
      %r1 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %b_h = arith.muli %b, %c56 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c57 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c55 : index
      %cy_0 = arith.remui %sy_0, %c56 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c56 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c57 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c55 : index
      %cx_0_0 = arith.remui %sx_0_0, %c56 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c192 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<6021120xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c57 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c55 : index
      %cx_0_1 = arith.remui %sx_0_1, %c56 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c192 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<6021120xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c57 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c55 : index
      %cx_0_2 = arith.remui %sx_0_2, %c56 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c192 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<6021120xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c57 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c55 : index
      %cy_1 = arith.remui %sy_1, %c56 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c56 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c57 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c55 : index
      %cx_1_0 = arith.remui %sx_1_0, %c56 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c192 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<6021120xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c57 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c55 : index
      %cx_1_1 = arith.remui %sx_1_1, %c56 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c192 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<6021120xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c57 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c55 : index
      %cx_1_2 = arith.remui %sx_1_2, %c56 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c192 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<6021120xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c57 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c55 : index
      %cy_2 = arith.remui %sy_2, %c56 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c56 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c57 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c55 : index
      %cx_2_0 = arith.remui %sx_2_0, %c56 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c192 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<6021120xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c57 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c55 : index
      %cx_2_1 = arith.remui %sx_2_1, %c56 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c192 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<6021120xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c57 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c55 : index
      %cx_2_2 = arith.remui %sx_2_2, %c56 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c192 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<6021120xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<1505280xf32>, %weight: memref<12288xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 150528 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 192 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 5376 : index
    %step_w = arith.constant 192 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<12288xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_0(%src: memref<501760xf32>, %bias: memref<64xf32>, %dst: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<501760xf32>
      %b = memref.load %bias[%c] : memref<64xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_0(%w: memref<18432xf32>, %out: memref<24576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c1 = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c192 : index
      %r = arith.divui %j, %c192 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c96 : index
      %oo = arith.remui %o, %c96 : index
      %oi = arith.muli %oo, %c192 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<18432xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<24576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<1505280xf32>, %weight: memref<24576xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 150528 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 192 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 5376 : index
    %step_w = arith.constant 192 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 1003520 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<24576xf32>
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
          memref.store %stored, %output[%store_address] : memref<1003520xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<1003520xf32>, %bias: memref<96xf32>, %out: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c96 : index
      %pix = arith.divui %i, %c96 : index
      %pn = arith.muli %pix, %c128 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<1003520xf32>
      %bv = memref.load %bias[%c] : memref<96xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc(%weight: memref<110592xf32>, %krsc: memref<110592xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 110592 : index
    %channels = arith.constant 96 : index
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
      %w = memref.load %weight[%index] : memref<110592xf32>
      memref.store %w, %krsc[%i] : memref<110592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<752640xf32>, %weight: memref<110592xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 75264 : index
    %batch_stride = arith.constant 75264 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 864 : index
    %taps = arith.constant 864 : index
    %kernel_w = arith.constant 288 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 2688 : index
    %step_w = arith.constant 96 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 28 : index
    %extent_h = arith.constant 28 : index
    %shift_h = arith.constant 27 : index
    %pad_w = arith.constant 96 : index
    %limit_w = arith.constant 2783 : index
    %extent_w = arith.constant 2688 : index
    %shift_w = arith.constant 2592 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 1003520 : index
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
          %x = memref.load %input[%address] : memref<752640xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<110592xf32>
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
          memref.store %stored, %output[%store_address] : memref<1003520xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_1(%src: memref<1003520xf32>, %bias: memref<128xf32>, %dst: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<1003520xf32>
      %b = memref.load %bias[%c] : memref<128xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_1(%w: memref<3072xf32>, %out: memref<6144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c192 : index
      %r = arith.divui %j, %c192 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c16 : index
      %oo = arith.remui %o, %c16 : index
      %oi = arith.muli %oo, %c192 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<3072xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<6144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_5(%input: memref<1505280xf32>, %weight: memref<6144xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 150528 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 192 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 5376 : index
    %step_w = arith.constant 192 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<6144xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_1(%w: memref<250880xf32>, %bias: memref<16xf32>, %out: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c16 : index
      %pix = arith.divui %i, %c16 : index
      %pn = arith.muli %pix, %c32 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<250880xf32>
      %bv = memref.load %bias[%c] : memref<16xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32(%x: memref<125440xf32>, %col: memref<3261440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c416 = arith.constant 416 : index
    %c400 = arith.constant 400 : index
    %c16 = arith.constant 16 : index
    %c5 = arith.constant 5 : index
    %c28 = arith.constant 28 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c30 = arith.constant 30 : index
    %c26 = arith.constant 26 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c416 : index
      %pix = arith.divui %j, %c416 : index
      %k_ok = arith.cmpi ult, %k, %c400 : index
      %kc = arith.remui %k, %c400 : index
      %ic = arith.remui %kc, %c16 : index
      %r0 = arith.divui %kc, %c16 : index
      %kw_i = arith.remui %r0, %c5 : index
      %kh_i = arith.divui %r0, %c5 : index
      %ox = arith.remui %pix, %c28 : index
      %r1 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r1, %c28 : index
      %nb = arith.divui %r1, %c28 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c2 : index
      %hiy = arith.cmpi ult, %py, %c30 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c26 : index
      %iy = arith.remui %sy, %c28 : index
      %lox = arith.cmpi uge, %px, %c2 : index
      %hix = arith.cmpi ult, %px, %c30 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c26 : index
      %ix = arith.remui %sx, %c28 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %bh = arith.muli %nb, %c28 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c28 : index
      %in_pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %in_pix, %c16 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<125440xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<3261440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32(%w: memref<12800xf32>, %out: memref<13312xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c416 = arith.constant 416 : index
    %c400 = arith.constant 400 : index
    %c16 = arith.constant 16 : index
    %c25 = arith.constant 25 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c416 : index
      %o = arith.divui %j, %c416 : index
      %k_ok = arith.cmpi ult, %k, %c400 : index
      %kc = arith.remui %k, %c400 : index
      %c = arith.remui %kc, %c16 : index
      %tap = arith.divui %kc, %c16 : index
      %oi = arith.muli %o, %c16 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c25 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<12800xf32>
      %ws = arith.select %k_ok, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<13312xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_6(%input: memref<3261440xf32>, %weight: memref<13312xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 326144 : index
    %batch_stride = arith.constant 326144 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 416 : index
    %taps = arith.constant 416 : index
    %kernel_w = arith.constant 416 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 11648 : index
    %step_w = arith.constant 416 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<3261440xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<13312xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_2(%src: memref<250880xf32>, %bias: memref<32xf32>, %dst: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<250880xf32>
      %b = memref.load %bias[%c] : memref<32xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_1(%x: memref<1505280xf32>, %out: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c28 = arith.constant 28 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c2 = arith.constant 2 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c192 : index
      %pix = arith.divui %i, %c192 : index
      %ox = arith.remui %pix, %c28 : index
      %r1 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %b_h = arith.muli %b, %c28 : index
      %h0 = arith.muli %oy, %c1 : index
      %w0 = arith.muli %ox, %c1 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c29 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c27 : index
      %cy_0 = arith.remui %sy_0, %c28 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c28 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c29 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c27 : index
      %cx_0_0 = arith.remui %sx_0_0, %c28 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c192 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<1505280xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c29 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c27 : index
      %cx_0_1 = arith.remui %sx_0_1, %c28 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c192 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<1505280xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c29 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c27 : index
      %cx_0_2 = arith.remui %sx_0_2, %c28 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c192 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<1505280xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c29 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c27 : index
      %cy_1 = arith.remui %sy_1, %c28 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c28 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c29 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c27 : index
      %cx_1_0 = arith.remui %sx_1_0, %c28 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c192 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<1505280xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c29 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c27 : index
      %cx_1_1 = arith.remui %sx_1_1, %c28 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c192 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<1505280xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c29 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c27 : index
      %cx_1_2 = arith.remui %sx_1_2, %c28 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c192 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<1505280xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c29 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c27 : index
      %cy_2 = arith.remui %sy_2, %c28 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c28 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c29 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c27 : index
      %cx_2_0 = arith.remui %sx_2_0, %c28 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c192 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<1505280xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c29 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c27 : index
      %cx_2_1 = arith.remui %sx_2_1, %c28 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c192 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<1505280xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c29 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c27 : index
      %cx_2_2 = arith.remui %sx_2_2, %c28 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c192 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<1505280xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_cat(%in_0: memref<501760xf32>, %in_1: memref<1003520xf32>, %in_2: memref<250880xf32>, %in_3: memref<250880xf32>, %dst: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c64 = arith.constant 64 : index
    %c192 = arith.constant 192 : index
    %c128 = arith.constant 128 : index
    %c224 = arith.constant 224 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c256 : index
      %pix = arith.divui %i, %c256 : index
      %in_b_0 = arith.cmpi ult, %ch, %c64 : index
      %lc_0 = arith.remui %ch, %c64 : index
      %pb_0 = arith.muli %pix, %c64 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<501760xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c64 : index
      %lt_1 = arith.cmpi ult, %ch, %c192 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c64 : index
      %lc_1 = arith.remui %sh_1, %c128 : index
      %pb_1 = arith.muli %pix, %c128 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<1003520xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c192 : index
      %lt_2 = arith.cmpi ult, %ch, %c224 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c0 : index
      %lc_2 = arith.remui %sh_2, %c32 : index
      %pb_2 = arith.muli %pix, %c32 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<250880xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c224 : index
      %lt_3 = arith.cmpi ult, %ch, %c256 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c0 : index
      %lc_3 = arith.remui %sh_3, %c32 : index
      %pb_3 = arith.muli %pix, %c32 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<250880xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_7(%input: memref<2007040xf32>, %weight: memref<32768xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 256 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 256 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 1003520 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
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
          memref.store %stored, %output[%store_address] : memref<1003520xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc_2(%w: memref<221184xf32>, %out: memref<294912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c128 : index
      %r = arith.divui %j, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %live = arith.cmpi ult, %o, %c192 : index
      %oo = arith.remui %o, %c192 : index
      %oi = arith.muli %oo, %c128 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<221184xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<294912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_8(%input: memref<1003520xf32>, %weight: memref<294912xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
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
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 2007040 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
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
          memref.store %stored, %output[%store_address] : memref<2007040xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<2007040xf32>, %bias: memref<192xf32>, %out: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c192 : index
      %pix = arith.divui %i, %c192 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<2007040xf32>
      %bv = memref.load %bias[%c] : memref<192xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_9(%input: memref<2007040xf32>, %weight: memref<8192xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 256 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 256 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc_3(%w: memref<76800xf32>, %out: memref<102400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c25 = arith.constant 25 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c32 : index
      %r = arith.divui %j, %c32 : index
      %tap = arith.remui %r, %c25 : index
      %o = arith.divui %r, %c25 : index
      %live = arith.cmpi ult, %o, %c96 : index
      %oo = arith.remui %o, %c96 : index
      %oi = arith.muli %oo, %c32 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c25 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<76800xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<102400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_10(%input: memref<250880xf32>, %weight: memref<102400xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 25088 : index
    %batch_stride = arith.constant 25088 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 800 : index
    %taps = arith.constant 800 : index
    %kernel_w = arith.constant 160 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 896 : index
    %step_w = arith.constant 32 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 29 : index
    %extent_h = arith.constant 28 : index
    %shift_h = arith.constant 26 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 959 : index
    %extent_w = arith.constant 896 : index
    %shift_w = arith.constant 832 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 1003520 : index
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
          %x = memref.load %input[%address] : memref<250880xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<102400xf32>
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
          memref.store %stored, %output[%store_address] : memref<1003520xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_max_pool_2(%x: memref<2007040xf32>, %out: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c28 = arith.constant 28 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c2 = arith.constant 2 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c256 : index
      %pix = arith.divui %i, %c256 : index
      %ox = arith.remui %pix, %c28 : index
      %r1 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %b_h = arith.muli %b, %c28 : index
      %h0 = arith.muli %oy, %c1 : index
      %w0 = arith.muli %ox, %c1 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c29 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c27 : index
      %cy_0 = arith.remui %sy_0, %c28 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c28 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c29 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c27 : index
      %cx_0_0 = arith.remui %sx_0_0, %c28 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c256 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<2007040xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c29 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c27 : index
      %cx_0_1 = arith.remui %sx_0_1, %c28 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c256 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<2007040xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c29 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c27 : index
      %cx_0_2 = arith.remui %sx_0_2, %c28 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c256 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<2007040xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c29 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c27 : index
      %cy_1 = arith.remui %sy_1, %c28 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c28 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c29 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c27 : index
      %cx_1_0 = arith.remui %sx_1_0, %c28 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c256 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<2007040xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c29 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c27 : index
      %cx_1_1 = arith.remui %sx_1_1, %c28 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c256 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<2007040xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c29 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c27 : index
      %cx_1_2 = arith.remui %sx_1_2, %c28 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c256 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<2007040xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c29 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c27 : index
      %cy_2 = arith.remui %sy_2, %c28 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c28 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c29 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c27 : index
      %cx_2_0 = arith.remui %sx_2_0, %c28 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c256 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<2007040xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c29 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c27 : index
      %cx_2_1 = arith.remui %sx_2_1, %c28 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c256 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<2007040xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c29 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c27 : index
      %cx_2_2 = arith.remui %sx_2_2, %c28 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c256 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<2007040xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_11(%input: memref<2007040xf32>, %weight: memref<16384xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 256 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 256 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_0(%in_0: memref<1003520xf32>, %in_1: memref<1505280xf32>, %in_2: memref<752640xf32>, %in_3: memref<501760xf32>, %dst: memref<3763200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c128 = arith.constant 128 : index
    %c320 = arith.constant 320 : index
    %c192 = arith.constant 192 : index
    %c64 = arith.constant 64 : index
    %c416 = arith.constant 416 : index
    %c96 = arith.constant 96 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c480 : index
      %pix = arith.divui %i, %c480 : index
      %in_b_0 = arith.cmpi ult, %ch, %c128 : index
      %lc_0 = arith.remui %ch, %c128 : index
      %pb_0 = arith.muli %pix, %c128 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<1003520xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c128 : index
      %lt_1 = arith.cmpi ult, %ch, %c320 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c64 : index
      %lc_1 = arith.remui %sh_1, %c192 : index
      %pb_1 = arith.muli %pix, %c192 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<1505280xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c320 : index
      %lt_2 = arith.cmpi ult, %ch, %c416 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c64 : index
      %lc_2 = arith.remui %sh_2, %c96 : index
      %pb_2 = arith.muli %pix, %c96 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<752640xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c416 : index
      %lt_3 = arith.cmpi ult, %ch, %c480 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c32 : index
      %lc_3 = arith.remui %sh_3, %c64 : index
      %pb_3 = arith.muli %pix, %c64 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<501760xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<3763200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_3(%x: memref<3763200xf32>, %out: memref<940800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %c14 = arith.constant 14 : index
    %c28 = arith.constant 28 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c480 : index
      %pix = arith.divui %i, %c480 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %b = arith.divui %r1, %c14 : index
      %b_h = arith.muli %b, %c28 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c29 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c27 : index
      %cy_0 = arith.remui %sy_0, %c28 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c28 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c29 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c27 : index
      %cx_0_0 = arith.remui %sx_0_0, %c28 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c480 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<3763200xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c29 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c27 : index
      %cx_0_1 = arith.remui %sx_0_1, %c28 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c480 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<3763200xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c29 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c27 : index
      %cx_0_2 = arith.remui %sx_0_2, %c28 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c480 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<3763200xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c29 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c27 : index
      %cy_1 = arith.remui %sy_1, %c28 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c28 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c29 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c27 : index
      %cx_1_0 = arith.remui %sx_1_0, %c28 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c480 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<3763200xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c29 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c27 : index
      %cx_1_1 = arith.remui %sx_1_1, %c28 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c480 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<3763200xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c29 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c27 : index
      %cx_1_2 = arith.remui %sx_1_2, %c28 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c480 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<3763200xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c29 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c27 : index
      %cy_2 = arith.remui %sy_2, %c28 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c28 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c29 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c27 : index
      %cx_2_0 = arith.remui %sx_2_0, %c28 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c480 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<3763200xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c29 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c27 : index
      %cx_2_1 = arith.remui %sx_2_1, %c28 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c480 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<3763200xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c29 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c27 : index
      %cx_2_2 = arith.remui %sx_2_2, %c28 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c480 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<3763200xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<940800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_4(%w: memref<92160xf32>, %out: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %c1 = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c480 : index
      %r = arith.divui %j, %c480 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c192 : index
      %oo = arith.remui %o, %c192 : index
      %oi = arith.muli %oo, %c480 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<92160xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<122880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_12(%input: memref<940800xf32>, %weight: memref<122880xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 94080 : index
    %batch_stride = arith.constant 94080 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 480 : index
    %taps = arith.constant 480 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 6720 : index
    %step_w = arith.constant 480 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<940800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<122880xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_3(%w: memref<501760xf32>, %bias: memref<192xf32>, %out: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c192 : index
      %pix = arith.divui %i, %c192 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<501760xf32>
      %bv = memref.load %bias[%c] : memref<192xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_5(%w: memref<46080xf32>, %out: memref<61440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %c1 = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c480 : index
      %r = arith.divui %j, %c480 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c96 : index
      %oo = arith.remui %o, %c96 : index
      %oi = arith.muli %oo, %c480 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<46080xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<61440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_13(%input: memref<940800xf32>, %weight: memref<61440xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 94080 : index
    %batch_stride = arith.constant 94080 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 480 : index
    %taps = arith.constant 480 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 6720 : index
    %step_w = arith.constant 480 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<940800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<61440xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_4(%w: memref<250880xf32>, %bias: memref<96xf32>, %out: memref<188160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c96 : index
      %pix = arith.divui %i, %c96 : index
      %pn = arith.muli %pix, %c128 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<250880xf32>
      %bv = memref.load %bias[%c] : memref<96xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_6(%w: memref<179712xf32>, %out: memref<221184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c9 = arith.constant 9 : index
    %c208 = arith.constant 208 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c96 : index
      %r = arith.divui %j, %c96 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %live = arith.cmpi ult, %o, %c208 : index
      %oo = arith.remui %o, %c208 : index
      %oi = arith.muli %oo, %c96 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<179712xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<221184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_14(%input: memref<188160xf32>, %weight: memref<221184xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 18816 : index
    %batch_stride = arith.constant 18816 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 864 : index
    %taps = arith.constant 864 : index
    %kernel_w = arith.constant 288 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 1344 : index
    %step_w = arith.constant 96 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 14 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 13 : index
    %pad_w = arith.constant 96 : index
    %limit_w = arith.constant 1439 : index
    %extent_w = arith.constant 1344 : index
    %shift_w = arith.constant 1248 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<188160xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<221184xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_5(%w: memref<501760xf32>, %bias: memref<208xf32>, %out: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c208 = arith.constant 208 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c208 : index
      %pix = arith.divui %i, %c208 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<501760xf32>
      %bv = memref.load %bias[%c] : memref<208xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<407680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_7(%w: memref<7680xf32>, %out: memref<15360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c480 : index
      %r = arith.divui %j, %c480 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c16 : index
      %oo = arith.remui %o, %c16 : index
      %oi = arith.muli %oo, %c480 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<7680xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<15360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_15(%input: memref<940800xf32>, %weight: memref<15360xf32>, %output: memref<62720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 94080 : index
    %batch_stride = arith.constant 94080 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 480 : index
    %taps = arith.constant 480 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 6720 : index
    %step_w = arith.constant 480 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 62720 : index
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
          %x = memref.load %input[%address] : memref<940800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<15360xf32>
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
          memref.store %stored, %output[%store_address] : memref<62720xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_6(%w: memref<62720xf32>, %bias: memref<16xf32>, %out: memref<31360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c16 : index
      %pix = arith.divui %i, %c16 : index
      %pn = arith.muli %pix, %c32 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<62720xf32>
      %bv = memref.load %bias[%c] : memref<16xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<31360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32_0(%x: memref<31360xf32>, %col: memref<815360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c416 = arith.constant 416 : index
    %c400 = arith.constant 400 : index
    %c16 = arith.constant 16 : index
    %c5 = arith.constant 5 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c12 = arith.constant 12 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c416 : index
      %pix = arith.divui %j, %c416 : index
      %k_ok = arith.cmpi ult, %k, %c400 : index
      %kc = arith.remui %k, %c400 : index
      %ic = arith.remui %kc, %c16 : index
      %r0 = arith.divui %kc, %c16 : index
      %kw_i = arith.remui %r0, %c5 : index
      %kh_i = arith.divui %r0, %c5 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %nb = arith.divui %r1, %c14 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c2 : index
      %hiy = arith.cmpi ult, %py, %c16 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c12 : index
      %iy = arith.remui %sy, %c14 : index
      %lox = arith.cmpi uge, %px, %c2 : index
      %hix = arith.cmpi ult, %px, %c16 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c12 : index
      %ix = arith.remui %sx, %c14 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %in_pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %in_pix, %c16 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<31360xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<815360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_0(%w: memref<19200xf32>, %out: memref<26624xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c416 = arith.constant 416 : index
    %c400 = arith.constant 400 : index
    %c16 = arith.constant 16 : index
    %c48 = arith.constant 48 : index
    %c25 = arith.constant 25 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c416 : index
      %o = arith.divui %j, %c416 : index
      %k_ok = arith.cmpi ult, %k, %c400 : index
      %kc = arith.remui %k, %c400 : index
      %c = arith.remui %kc, %c16 : index
      %tap = arith.divui %kc, %c16 : index
      %o_ok = arith.cmpi ult, %o, %c48 : index
      %live = arith.andi %k_ok, %o_ok : i1
      %oo = arith.remui %o, %c48 : index
      %oi = arith.muli %oo, %c16 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c25 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<19200xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<26624xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_16(%input: memref<815360xf32>, %weight: memref<26624xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 81536 : index
    %batch_stride = arith.constant 81536 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 416 : index
    %taps = arith.constant 416 : index
    %kernel_w = arith.constant 416 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 5824 : index
    %step_w = arith.constant 416 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 125440 : index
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
          %x = memref.load %input[%address] : memref<815360xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<26624xf32>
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
          memref.store %stored, %output[%store_address] : memref<125440xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_7(%w: memref<125440xf32>, %bias: memref<48xf32>, %out: memref<94080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c48 = arith.constant 48 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c48 : index
      %pix = arith.divui %i, %c48 : index
      %pn = arith.muli %pix, %c64 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<125440xf32>
      %bv = memref.load %bias[%c] : memref<48xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<94080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_4(%x: memref<940800xf32>, %out: memref<940800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c480 = arith.constant 480 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c2 = arith.constant 2 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c480 : index
      %pix = arith.divui %i, %c480 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %b = arith.divui %r1, %c14 : index
      %b_h = arith.muli %b, %c14 : index
      %h0 = arith.muli %oy, %c1 : index
      %w0 = arith.muli %ox, %c1 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c15 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c13 : index
      %cy_0 = arith.remui %sy_0, %c14 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c14 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c15 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c13 : index
      %cx_0_0 = arith.remui %sx_0_0, %c14 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c480 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<940800xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c15 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c13 : index
      %cx_0_1 = arith.remui %sx_0_1, %c14 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c480 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<940800xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c15 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c13 : index
      %cx_0_2 = arith.remui %sx_0_2, %c14 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c480 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<940800xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c15 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c13 : index
      %cy_1 = arith.remui %sy_1, %c14 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c14 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c15 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c13 : index
      %cx_1_0 = arith.remui %sx_1_0, %c14 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c480 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<940800xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c15 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c13 : index
      %cx_1_1 = arith.remui %sx_1_1, %c14 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c480 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<940800xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c15 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c13 : index
      %cx_1_2 = arith.remui %sx_1_2, %c14 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c480 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<940800xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c15 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c13 : index
      %cy_2 = arith.remui %sy_2, %c14 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c14 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c15 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c13 : index
      %cx_2_0 = arith.remui %sx_2_0, %c14 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c480 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<940800xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c15 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c13 : index
      %cx_2_1 = arith.remui %sx_2_1, %c14 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c480 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<940800xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c15 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c13 : index
      %cx_2_2 = arith.remui %sx_2_2, %c14 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c480 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<940800xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<940800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_17(%input: memref<940800xf32>, %weight: memref<30720xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 94080 : index
    %batch_stride = arith.constant 94080 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 480 : index
    %taps = arith.constant 480 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 6720 : index
    %step_w = arith.constant 480 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 125440 : index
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
          %x = memref.load %input[%address] : memref<940800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<30720xf32>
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
          memref.store %stored, %output[%store_address] : memref<125440xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_3(%src: memref<125440xf32>, %bias: memref<64xf32>, %dst: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<125440xf32>
      %b = memref.load %bias[%c] : memref<64xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_cat_1(%in_0: memref<376320xf32>, %in_1: memref<407680xf32>, %in_2: memref<94080xf32>, %in_3: memref<125440xf32>, %dst: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c192 = arith.constant 192 : index
    %c400 = arith.constant 400 : index
    %c208 = arith.constant 208 : index
    %c16 = arith.constant 16 : index
    %c448 = arith.constant 448 : index
    %c48 = arith.constant 48 : index
    %c32 = arith.constant 32 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c512 : index
      %pix = arith.divui %i, %c512 : index
      %in_b_0 = arith.cmpi ult, %ch, %c192 : index
      %lc_0 = arith.remui %ch, %c192 : index
      %pb_0 = arith.muli %pix, %c192 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<376320xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c192 : index
      %lt_1 = arith.cmpi ult, %ch, %c400 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c16 : index
      %lc_1 = arith.remui %sh_1, %c208 : index
      %pb_1 = arith.muli %pix, %c208 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<407680xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c400 : index
      %lt_2 = arith.cmpi ult, %ch, %c448 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c32 : index
      %lc_2 = arith.remui %sh_2, %c48 : index
      %pb_2 = arith.muli %pix, %c48 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<94080xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c448 : index
      %lt_3 = arith.cmpi ult, %ch, %c512 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c0 : index
      %lc_3 = arith.remui %sh_3, %c64 : index
      %pb_3 = arith.muli %pix, %c64 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<125440xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_8(%w: memref<81920xf32>, %out: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c512 : index
      %r = arith.divui %j, %c512 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c160 : index
      %oo = arith.remui %o, %c160 : index
      %oi = arith.muli %oo, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<81920xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<131072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_18(%input: memref<1003520xf32>, %weight: memref<131072xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 512 : index
    %kernel_w = arith.constant 512 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_8(%w: memref<501760xf32>, %bias: memref<160xf32>, %out: memref<313600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c160 : index
      %pix = arith.divui %i, %c160 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<501760xf32>
      %bv = memref.load %bias[%c] : memref<160xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<313600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_9(%w: memref<57344xf32>, %out: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c112 = arith.constant 112 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c512 : index
      %r = arith.divui %j, %c512 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c112 : index
      %oo = arith.remui %o, %c112 : index
      %oi = arith.muli %oo, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<57344xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<65536xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_19(%input: memref<1003520xf32>, %weight: memref<65536xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 512 : index
    %kernel_w = arith.constant 512 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<65536xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_9(%w: memref<250880xf32>, %bias: memref<112xf32>, %out: memref<219520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c112 = arith.constant 112 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c112 : index
      %pix = arith.divui %i, %c112 : index
      %pn = arith.muli %pix, %c128 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<250880xf32>
      %bv = memref.load %bias[%c] : memref<112xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<219520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32_1(%x: memref<219520xf32>, %col: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c1008 = arith.constant 1008 : index
    %c112 = arith.constant 112 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c1024 : index
      %pix = arith.divui %j, %c1024 : index
      %k_ok = arith.cmpi ult, %k, %c1008 : index
      %kc = arith.remui %k, %c1008 : index
      %ic = arith.remui %kc, %c112 : index
      %r0 = arith.divui %kc, %c112 : index
      %kw_i = arith.remui %r0, %c3 : index
      %kh_i = arith.divui %r0, %c3 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %nb = arith.divui %r1, %c14 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c15 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c13 : index
      %iy = arith.remui %sy, %c14 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c15 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c13 : index
      %ix = arith.remui %sx, %c14 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %in_pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %in_pix, %c112 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<219520xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_1(%w: memref<225792xf32>, %out: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c1008 = arith.constant 1008 : index
    %c112 = arith.constant 112 : index
    %c224 = arith.constant 224 : index
    %c9 = arith.constant 9 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c1024 : index
      %o = arith.divui %j, %c1024 : index
      %k_ok = arith.cmpi ult, %k, %c1008 : index
      %kc = arith.remui %k, %c1008 : index
      %c = arith.remui %kc, %c112 : index
      %tap = arith.divui %kc, %c112 : index
      %o_ok = arith.cmpi ult, %o, %c224 : index
      %live = arith.andi %k_ok, %o_ok : i1
      %oo = arith.remui %o, %c224 : index
      %oi = arith.muli %oo, %c112 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<225792xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_20(%input: memref<2007040xf32>, %weight: memref<262144xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 1024 : index
    %taps = arith.constant 1024 : index
    %kernel_w = arith.constant 1024 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 14336 : index
    %step_w = arith.constant 1024 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<262144xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_10(%w: memref<501760xf32>, %bias: memref<224xf32>, %out: memref<439040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c224 = arith.constant 224 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c224 : index
      %pix = arith.divui %i, %c224 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<501760xf32>
      %bv = memref.load %bias[%c] : memref<224xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<439040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_10(%w: memref<12288xf32>, %out: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c512 : index
      %r = arith.divui %j, %c512 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c24 : index
      %oo = arith.remui %o, %c24 : index
      %oi = arith.muli %oo, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<12288xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_21(%input: memref<1003520xf32>, %weight: memref<16384xf32>, %output: memref<62720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 512 : index
    %kernel_w = arith.constant 512 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 62720 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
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
          memref.store %stored, %output[%store_address] : memref<62720xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_11(%w: memref<62720xf32>, %bias: memref<24xf32>, %out: memref<47040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c24 : index
      %pix = arith.divui %i, %c24 : index
      %pn = arith.muli %pix, %c32 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<62720xf32>
      %bv = memref.load %bias[%c] : memref<24xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<47040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32_2(%x: memref<47040xf32>, %col: memref<1191680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c608 = arith.constant 608 : index
    %c600 = arith.constant 600 : index
    %c24 = arith.constant 24 : index
    %c5 = arith.constant 5 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c12 = arith.constant 12 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c608 : index
      %pix = arith.divui %j, %c608 : index
      %k_ok = arith.cmpi ult, %k, %c600 : index
      %kc = arith.remui %k, %c600 : index
      %ic = arith.remui %kc, %c24 : index
      %r0 = arith.divui %kc, %c24 : index
      %kw_i = arith.remui %r0, %c5 : index
      %kh_i = arith.divui %r0, %c5 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %nb = arith.divui %r1, %c14 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c2 : index
      %hiy = arith.cmpi ult, %py, %c16 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c12 : index
      %iy = arith.remui %sy, %c14 : index
      %lox = arith.cmpi uge, %px, %c2 : index
      %hix = arith.cmpi ult, %px, %c16 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c12 : index
      %ix = arith.remui %sx, %c14 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %in_pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %in_pix, %c24 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<47040xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<1191680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_2(%w: memref<38400xf32>, %out: memref<38912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c608 = arith.constant 608 : index
    %c600 = arith.constant 600 : index
    %c24 = arith.constant 24 : index
    %c25 = arith.constant 25 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c608 : index
      %o = arith.divui %j, %c608 : index
      %k_ok = arith.cmpi ult, %k, %c600 : index
      %kc = arith.remui %k, %c600 : index
      %c = arith.remui %kc, %c24 : index
      %tap = arith.divui %kc, %c24 : index
      %oi = arith.muli %o, %c24 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c25 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<38400xf32>
      %ws = arith.select %k_ok, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<38912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_22(%input: memref<1191680xf32>, %weight: memref<38912xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 119168 : index
    %batch_stride = arith.constant 119168 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 608 : index
    %taps = arith.constant 608 : index
    %kernel_w = arith.constant 608 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 8512 : index
    %step_w = arith.constant 608 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 125440 : index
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
          %x = memref.load %input[%address] : memref<1191680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<38912xf32>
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
          memref.store %stored, %output[%store_address] : memref<125440xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_max_pool_5(%x: memref<1003520xf32>, %out: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c2 = arith.constant 2 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c512 : index
      %pix = arith.divui %i, %c512 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %b = arith.divui %r1, %c14 : index
      %b_h = arith.muli %b, %c14 : index
      %h0 = arith.muli %oy, %c1 : index
      %w0 = arith.muli %ox, %c1 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c15 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c13 : index
      %cy_0 = arith.remui %sy_0, %c14 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c14 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c15 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c13 : index
      %cx_0_0 = arith.remui %sx_0_0, %c14 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c512 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<1003520xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c15 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c13 : index
      %cx_0_1 = arith.remui %sx_0_1, %c14 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c512 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<1003520xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c15 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c13 : index
      %cx_0_2 = arith.remui %sx_0_2, %c14 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c512 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<1003520xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c15 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c13 : index
      %cy_1 = arith.remui %sy_1, %c14 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c14 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c15 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c13 : index
      %cx_1_0 = arith.remui %sx_1_0, %c14 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c512 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<1003520xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c15 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c13 : index
      %cx_1_1 = arith.remui %sx_1_1, %c14 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c512 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<1003520xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c15 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c13 : index
      %cx_1_2 = arith.remui %sx_1_2, %c14 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c512 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<1003520xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c15 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c13 : index
      %cy_2 = arith.remui %sy_2, %c14 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c14 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c15 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c13 : index
      %cx_2_0 = arith.remui %sx_2_0, %c14 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c512 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<1003520xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c15 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c13 : index
      %cx_2_1 = arith.remui %sx_2_1, %c14 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c512 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<1003520xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c15 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c13 : index
      %cx_2_2 = arith.remui %sx_2_2, %c14 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c512 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<1003520xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_23(%input: memref<1003520xf32>, %weight: memref<32768xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 512 : index
    %kernel_w = arith.constant 512 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 125440 : index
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
          %x = memref.load %input[%address] : memref<1003520xf32>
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
          memref.store %stored, %output[%store_address] : memref<125440xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_2(%in_0: memref<313600xf32>, %in_1: memref<439040xf32>, %in_2: memref<125440xf32>, %in_3: memref<125440xf32>, %dst: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c160 = arith.constant 160 : index
    %c384 = arith.constant 384 : index
    %c224 = arith.constant 224 : index
    %c64 = arith.constant 64 : index
    %c448 = arith.constant 448 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c512 : index
      %pix = arith.divui %i, %c512 : index
      %in_b_0 = arith.cmpi ult, %ch, %c160 : index
      %lc_0 = arith.remui %ch, %c160 : index
      %pb_0 = arith.muli %pix, %c160 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<313600xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c160 : index
      %lt_1 = arith.cmpi ult, %ch, %c384 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c64 : index
      %lc_1 = arith.remui %sh_1, %c224 : index
      %pb_1 = arith.muli %pix, %c224 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<439040xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c384 : index
      %lt_2 = arith.cmpi ult, %ch, %c448 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c0 : index
      %lc_2 = arith.remui %sh_2, %c64 : index
      %pb_2 = arith.muli %pix, %c64 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<125440xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c448 : index
      %lt_3 = arith.cmpi ult, %ch, %c512 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c0 : index
      %lc_3 = arith.remui %sh_3, %c64 : index
      %pb_3 = arith.muli %pix, %c64 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<125440xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_bias_tail_4(%src: memref<250880xf32>, %bias: memref<128xf32>, %dst: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<250880xf32>
      %b = memref.load %bias[%c] : memref<128xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_0(%weight: memref<294912xf32>, %krsc: memref<294912xf32>) {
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

  func.func @conv2d_24(%input: memref<250880xf32>, %weight: memref<294912xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 25088 : index
    %batch_stride = arith.constant 25088 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 1152 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 1792 : index
    %step_w = arith.constant 128 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 14 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 13 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 1919 : index
    %extent_w = arith.constant 1792 : index
    %shift_w = arith.constant 1664 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<250880xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_5(%src: memref<501760xf32>, %bias: memref<256xf32>, %dst: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<501760xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_cat_3(%in_0: memref<250880xf32>, %in_1: memref<501760xf32>, %in_2: memref<125440xf32>, %in_3: memref<125440xf32>, %dst: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c128 = arith.constant 128 : index
    %c384 = arith.constant 384 : index
    %c256 = arith.constant 256 : index
    %c448 = arith.constant 448 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c512 : index
      %pix = arith.divui %i, %c512 : index
      %in_b_0 = arith.cmpi ult, %ch, %c128 : index
      %lc_0 = arith.remui %ch, %c128 : index
      %pb_0 = arith.muli %pix, %c128 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<250880xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c128 : index
      %lt_1 = arith.cmpi ult, %ch, %c384 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c128 : index
      %lc_1 = arith.remui %sh_1, %c256 : index
      %pb_1 = arith.muli %pix, %c256 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<501760xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c384 : index
      %lt_2 = arith.cmpi ult, %ch, %c448 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c0 : index
      %lc_2 = arith.remui %sh_2, %c64 : index
      %pb_2 = arith.muli %pix, %c64 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<125440xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c448 : index
      %lt_3 = arith.cmpi ult, %ch, %c512 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c0 : index
      %lc_3 = arith.remui %sh_3, %c64 : index
      %pb_3 = arith.muli %pix, %c64 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<125440xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_11(%w: memref<73728xf32>, %out: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c512 : index
      %r = arith.divui %j, %c512 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c144 : index
      %oo = arith.remui %o, %c144 : index
      %oi = arith.muli %oo, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<73728xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<131072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_reduce_12(%w: memref<501760xf32>, %bias: memref<144xf32>, %out: memref<282240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c144 : index
      %pix = arith.divui %i, %c144 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<501760xf32>
      %bv = memref.load %bias[%c] : memref<144xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<282240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32_3(%x: memref<282240xf32>, %col: memref<2571520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1312 = arith.constant 1312 : index
    %c1296 = arith.constant 1296 : index
    %c144 = arith.constant 144 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c1312 : index
      %pix = arith.divui %j, %c1312 : index
      %k_ok = arith.cmpi ult, %k, %c1296 : index
      %kc = arith.remui %k, %c1296 : index
      %ic = arith.remui %kc, %c144 : index
      %r0 = arith.divui %kc, %c144 : index
      %kw_i = arith.remui %r0, %c3 : index
      %kh_i = arith.divui %r0, %c3 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %nb = arith.divui %r1, %c14 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c15 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c13 : index
      %iy = arith.remui %sy, %c14 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c15 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c13 : index
      %ix = arith.remui %sx, %c14 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %in_pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %in_pix, %c144 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<282240xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<2571520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_3(%w: memref<373248xf32>, %out: memref<503808xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1312 = arith.constant 1312 : index
    %c1296 = arith.constant 1296 : index
    %c144 = arith.constant 144 : index
    %c288 = arith.constant 288 : index
    %c9 = arith.constant 9 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c1312 : index
      %o = arith.divui %j, %c1312 : index
      %k_ok = arith.cmpi ult, %k, %c1296 : index
      %kc = arith.remui %k, %c1296 : index
      %c = arith.remui %kc, %c144 : index
      %tap = arith.divui %kc, %c144 : index
      %o_ok = arith.cmpi ult, %o, %c288 : index
      %live = arith.andi %k_ok, %o_ok : i1
      %oo = arith.remui %o, %c288 : index
      %oi = arith.muli %oo, %c144 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<373248xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<503808xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_25(%input: memref<2571520xf32>, %weight: memref<503808xf32>, %output: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 257152 : index
    %batch_stride = arith.constant 257152 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 1312 : index
    %taps = arith.constant 1312 : index
    %kernel_w = arith.constant 1312 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 18368 : index
    %step_w = arith.constant 1312 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 752640 : index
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
          %x = memref.load %input[%address] : memref<2571520xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<503808xf32>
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
          memref.store %stored, %output[%store_address] : memref<752640xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_13(%w: memref<752640xf32>, %bias: memref<288xf32>, %out: memref<564480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c288 = arith.constant 288 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c288 : index
      %pix = arith.divui %i, %c288 : index
      %pn = arith.muli %pix, %c384 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<752640xf32>
      %bv = memref.load %bias[%c] : memref<288xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<564480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_bias_tail_6(%src: memref<62720xf32>, %bias: memref<32xf32>, %dst: memref<62720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<62720xf32>
      %b = memref.load %bias[%c] : memref<32xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<62720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_1(%weight: memref<51200xf32>, %krsc: memref<51200xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 51200 : index
    %channels = arith.constant 32 : index
    %taps = arith.constant 25 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<51200xf32>
      memref.store %w, %krsc[%i] : memref<51200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_26(%input: memref<62720xf32>, %weight: memref<51200xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 6272 : index
    %batch_stride = arith.constant 6272 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 800 : index
    %taps = arith.constant 800 : index
    %kernel_w = arith.constant 160 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 448 : index
    %step_w = arith.constant 32 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 15 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 12 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 511 : index
    %extent_w = arith.constant 448 : index
    %shift_w = arith.constant 384 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 125440 : index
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
          %x = memref.load %input[%address] : memref<62720xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<51200xf32>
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
          memref.store %stored, %output[%store_address] : memref<125440xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_4(%in_0: memref<219520xf32>, %in_1: memref<564480xf32>, %in_2: memref<125440xf32>, %in_3: memref<125440xf32>, %dst: memref<1034880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c528 = arith.constant 528 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c112 = arith.constant 112 : index
    %c400 = arith.constant 400 : index
    %c288 = arith.constant 288 : index
    %c176 = arith.constant 176 : index
    %c464 = arith.constant 464 : index
    %c64 = arith.constant 64 : index
    %c48 = arith.constant 48 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c528 : index
      %pix = arith.divui %i, %c528 : index
      %in_b_0 = arith.cmpi ult, %ch, %c112 : index
      %lc_0 = arith.remui %ch, %c112 : index
      %pb_0 = arith.muli %pix, %c112 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<219520xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c112 : index
      %lt_1 = arith.cmpi ult, %ch, %c400 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c176 : index
      %lc_1 = arith.remui %sh_1, %c288 : index
      %pb_1 = arith.muli %pix, %c288 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<564480xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c400 : index
      %lt_2 = arith.cmpi ult, %ch, %c464 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c48 : index
      %lc_2 = arith.remui %sh_2, %c64 : index
      %pb_2 = arith.muli %pix, %c64 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<125440xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c464 : index
      %lt_3 = arith.cmpi ult, %ch, %c528 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c48 : index
      %lc_3 = arith.remui %sh_3, %c64 : index
      %pb_3 = arith.muli %pix, %c64 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<125440xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<1034880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32_4(%x: memref<1034880xf32>, %col: memref<1066240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c544 = arith.constant 544 : index
    %c528 = arith.constant 528 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c544 : index
      %pix = arith.divui %j, %c544 : index
      %k_ok = arith.cmpi ult, %k, %c528 : index
      %kc = arith.remui %k, %c528 : index
      %ic = arith.remui %kc, %c528 : index
      %r0 = arith.divui %kc, %c528 : index
      %pc = arith.muli %pix, %c528 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<1034880xf32>
      %v = arith.select %k_ok, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<1066240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_4(%w: memref<135168xf32>, %out: memref<139264xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c544 = arith.constant 544 : index
    %c528 = arith.constant 528 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c544 : index
      %o = arith.divui %j, %c544 : index
      %k_ok = arith.cmpi ult, %k, %c528 : index
      %kc = arith.remui %k, %c528 : index
      %c = arith.remui %kc, %c528 : index
      %tap = arith.divui %kc, %c528 : index
      %oi = arith.muli %o, %c528 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<135168xf32>
      %ws = arith.select %k_ok, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<139264xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_27(%input: memref<1066240xf32>, %weight: memref<139264xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 106624 : index
    %batch_stride = arith.constant 106624 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 544 : index
    %taps = arith.constant 544 : index
    %kernel_w = arith.constant 544 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7616 : index
    %step_w = arith.constant 544 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 501760 : index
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
          %x = memref.load %input[%address] : memref<1066240xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<139264xf32>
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
          memref.store %stored, %output[%store_address] : memref<501760xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc_pad32_5(%w: memref<84480xf32>, %out: memref<139264xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c544 = arith.constant 544 : index
    %c528 = arith.constant 528 : index
    %c160 = arith.constant 160 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c544 : index
      %o = arith.divui %j, %c544 : index
      %k_ok = arith.cmpi ult, %k, %c528 : index
      %kc = arith.remui %k, %c528 : index
      %c = arith.remui %kc, %c528 : index
      %tap = arith.divui %kc, %c528 : index
      %o_ok = arith.cmpi ult, %o, %c160 : index
      %live = arith.andi %k_ok, %o_ok : i1
      %oo = arith.remui %o, %c160 : index
      %oi = arith.muli %oo, %c528 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<84480xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<139264xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_12(%w: memref<460800xf32>, %out: memref<552960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c9 = arith.constant 9 : index
    %c320 = arith.constant 320 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c160 : index
      %r = arith.divui %j, %c160 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %live = arith.cmpi ult, %o, %c320 : index
      %oo = arith.remui %o, %c320 : index
      %oi = arith.muli %oo, %c160 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<460800xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<552960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_28(%input: memref<313600xf32>, %weight: memref<552960xf32>, %output: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 31360 : index
    %batch_stride = arith.constant 31360 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 1440 : index
    %taps = arith.constant 1440 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 2240 : index
    %step_w = arith.constant 160 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 14 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 13 : index
    %pad_w = arith.constant 160 : index
    %limit_w = arith.constant 2399 : index
    %extent_w = arith.constant 2240 : index
    %shift_w = arith.constant 2080 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 752640 : index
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
          %x = memref.load %input[%address] : memref<313600xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<552960xf32>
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
          memref.store %stored, %output[%store_address] : memref<752640xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_14(%w: memref<752640xf32>, %bias: memref<320xf32>, %out: memref<627200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c320 = arith.constant 320 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c320 : index
      %pix = arith.divui %i, %c320 : index
      %pn = arith.muli %pix, %c384 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<752640xf32>
      %bv = memref.load %bias[%c] : memref<320xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<627200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_6(%w: memref<16896xf32>, %out: memref<17408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c544 = arith.constant 544 : index
    %c528 = arith.constant 528 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c544 : index
      %o = arith.divui %j, %c544 : index
      %k_ok = arith.cmpi ult, %k, %c528 : index
      %kc = arith.remui %k, %c528 : index
      %c = arith.remui %kc, %c528 : index
      %tap = arith.divui %kc, %c528 : index
      %oi = arith.muli %o, %c528 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<16896xf32>
      %ws = arith.select %k_ok, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<17408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_29(%input: memref<1066240xf32>, %weight: memref<17408xf32>, %output: memref<62720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 106624 : index
    %batch_stride = arith.constant 106624 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 544 : index
    %taps = arith.constant 544 : index
    %kernel_w = arith.constant 544 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7616 : index
    %step_w = arith.constant 544 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 62720 : index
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
          %x = memref.load %input[%address] : memref<1066240xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<17408xf32>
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
          memref.store %stored, %output[%store_address] : memref<62720xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc_2(%weight: memref<102400xf32>, %krsc: memref<102400xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 102400 : index
    %channels = arith.constant 32 : index
    %taps = arith.constant 25 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<102400xf32>
      memref.store %w, %krsc[%i] : memref<102400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_30(%input: memref<62720xf32>, %weight: memref<102400xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 6272 : index
    %batch_stride = arith.constant 6272 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 800 : index
    %taps = arith.constant 800 : index
    %kernel_w = arith.constant 160 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 448 : index
    %step_w = arith.constant 32 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 15 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 12 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 511 : index
    %extent_w = arith.constant 448 : index
    %shift_w = arith.constant 384 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<62720xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<102400xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_max_pool_6(%x: memref<1034880xf32>, %out: memref<1034880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c528 = arith.constant 528 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c2 = arith.constant 2 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c528 : index
      %pix = arith.divui %i, %c528 : index
      %ox = arith.remui %pix, %c14 : index
      %r1 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %b = arith.divui %r1, %c14 : index
      %b_h = arith.muli %b, %c14 : index
      %h0 = arith.muli %oy, %c1 : index
      %w0 = arith.muli %ox, %c1 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c15 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c13 : index
      %cy_0 = arith.remui %sy_0, %c14 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c14 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c15 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c13 : index
      %cx_0_0 = arith.remui %sx_0_0, %c14 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c528 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<1034880xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c15 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c13 : index
      %cx_0_1 = arith.remui %sx_0_1, %c14 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c528 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<1034880xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c15 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c13 : index
      %cx_0_2 = arith.remui %sx_0_2, %c14 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c528 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<1034880xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c15 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c13 : index
      %cy_1 = arith.remui %sy_1, %c14 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c14 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c15 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c13 : index
      %cx_1_0 = arith.remui %sx_1_0, %c14 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c528 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<1034880xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c15 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c13 : index
      %cx_1_1 = arith.remui %sx_1_1, %c14 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c528 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<1034880xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c15 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c13 : index
      %cx_1_2 = arith.remui %sx_1_2, %c14 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c528 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<1034880xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c15 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c13 : index
      %cy_2 = arith.remui %sy_2, %c14 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c14 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c15 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c13 : index
      %cx_2_0 = arith.remui %sx_2_0, %c14 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c528 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<1034880xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c15 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c13 : index
      %cx_2_1 = arith.remui %sx_2_1, %c14 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c528 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<1034880xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c15 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c13 : index
      %cx_2_2 = arith.remui %sx_2_2, %c14 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c528 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<1034880xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<1034880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_7(%w: memref<67584xf32>, %out: memref<69632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c544 = arith.constant 544 : index
    %c528 = arith.constant 528 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c544 : index
      %o = arith.divui %j, %c544 : index
      %k_ok = arith.cmpi ult, %k, %c528 : index
      %kc = arith.remui %k, %c528 : index
      %c = arith.remui %kc, %c528 : index
      %tap = arith.divui %kc, %c528 : index
      %oi = arith.muli %o, %c528 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<67584xf32>
      %ws = arith.select %k_ok, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<69632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_31(%input: memref<1066240xf32>, %weight: memref<69632xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 106624 : index
    %batch_stride = arith.constant 106624 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 544 : index
    %taps = arith.constant 544 : index
    %kernel_w = arith.constant 544 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 7616 : index
    %step_w = arith.constant 544 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 250880 : index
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
          %x = memref.load %input[%address] : memref<1066240xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<69632xf32>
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
          memref.store %stored, %output[%store_address] : memref<250880xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_5(%in_0: memref<501760xf32>, %in_1: memref<627200xf32>, %in_2: memref<250880xf32>, %in_3: memref<250880xf32>, %dst: memref<1630720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c256 = arith.constant 256 : index
    %c576 = arith.constant 576 : index
    %c320 = arith.constant 320 : index
    %c64 = arith.constant 64 : index
    %c704 = arith.constant 704 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c832 : index
      %pix = arith.divui %i, %c832 : index
      %in_b_0 = arith.cmpi ult, %ch, %c256 : index
      %lc_0 = arith.remui %ch, %c256 : index
      %pb_0 = arith.muli %pix, %c256 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<501760xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c256 : index
      %lt_1 = arith.cmpi ult, %ch, %c576 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c64 : index
      %lc_1 = arith.remui %sh_1, %c320 : index
      %pb_1 = arith.muli %pix, %c320 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<627200xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c576 : index
      %lt_2 = arith.cmpi ult, %ch, %c704 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c64 : index
      %lc_2 = arith.remui %sh_2, %c128 : index
      %pb_2 = arith.muli %pix, %c128 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<250880xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c704 : index
      %lt_3 = arith.cmpi ult, %ch, %c832 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c64 : index
      %lc_3 = arith.remui %sh_3, %c128 : index
      %pb_3 = arith.muli %pix, %c128 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<250880xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<1630720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_7(%x: memref<1630720xf32>, %out: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %c7 = arith.constant 7 : index
    %c14 = arith.constant 14 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c832 : index
      %pix = arith.divui %i, %c832 : index
      %ox = arith.remui %pix, %c7 : index
      %r1 = arith.divui %pix, %c7 : index
      %oy = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %b_h = arith.muli %b, %c14 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c15 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c13 : index
      %cy_0 = arith.remui %sy_0, %c14 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c14 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c15 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c13 : index
      %cx_0_0 = arith.remui %sx_0_0, %c14 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c832 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<1630720xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c15 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c13 : index
      %cx_0_1 = arith.remui %sx_0_1, %c14 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c832 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<1630720xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c15 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c13 : index
      %cx_0_2 = arith.remui %sx_0_2, %c14 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c832 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<1630720xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c15 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c13 : index
      %cy_1 = arith.remui %sy_1, %c14 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c14 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c15 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c13 : index
      %cx_1_0 = arith.remui %sx_1_0, %c14 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c832 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<1630720xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c15 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c13 : index
      %cx_1_1 = arith.remui %sx_1_1, %c14 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c832 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<1630720xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c15 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c13 : index
      %cx_1_2 = arith.remui %sx_1_2, %c14 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c832 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<1630720xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c15 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c13 : index
      %cy_2 = arith.remui %sy_2, %c14 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c14 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c15 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c13 : index
      %cx_2_0 = arith.remui %sx_2_0, %c14 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c832 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<1630720xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c15 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c13 : index
      %cx_2_1 = arith.remui %sx_2_1, %c14 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c832 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<1630720xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c15 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c13 : index
      %cx_2_2 = arith.remui %sx_2_2, %c14 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c832 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<1630720xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<407680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_32(%input: memref<407680xf32>, %weight: memref<212992xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 40768 : index
    %batch_stride = arith.constant 40768 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 832 : index
    %taps = arith.constant 832 : index
    %kernel_w = arith.constant 832 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 5824 : index
    %step_w = arith.constant 832 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 125440 : index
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
          %x = memref.load %input[%address] : memref<407680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<212992xf32>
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
          memref.store %stored, %output[%store_address] : memref<125440xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_7(%src: memref<125440xf32>, %bias: memref<256xf32>, %dst: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<125440xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_13(%w: memref<133120xf32>, %out: memref<212992xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %c1 = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c832 : index
      %r = arith.divui %j, %c832 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c160 : index
      %oo = arith.remui %o, %c160 : index
      %oi = arith.muli %oo, %c832 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<133120xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<212992xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_reduce_15(%w: memref<125440xf32>, %bias: memref<160xf32>, %out: memref<78400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c160 : index
      %pix = arith.divui %i, %c160 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<125440xf32>
      %bv = memref.load %bias[%c] : memref<160xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<78400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_33(%input: memref<78400xf32>, %weight: memref<552960xf32>, %output: memref<188160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 7840 : index
    %batch_stride = arith.constant 7840 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 1440 : index
    %taps = arith.constant 1440 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 1120 : index
    %step_w = arith.constant 160 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 7 : index
    %extent_h = arith.constant 7 : index
    %shift_h = arith.constant 6 : index
    %pad_w = arith.constant 160 : index
    %limit_w = arith.constant 1279 : index
    %extent_w = arith.constant 1120 : index
    %shift_w = arith.constant 960 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 188160 : index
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
          %x = memref.load %input[%address] : memref<78400xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<552960xf32>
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
          memref.store %stored, %output[%store_address] : memref<188160xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_16(%w: memref<188160xf32>, %bias: memref<320xf32>, %out: memref<156800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c320 = arith.constant 320 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c320 : index
      %pix = arith.divui %i, %c320 : index
      %pn = arith.muli %pix, %c384 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<188160xf32>
      %bv = memref.load %bias[%c] : memref<320xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<156800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_34(%input: memref<407680xf32>, %weight: memref<26624xf32>, %output: memref<15680xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 40768 : index
    %batch_stride = arith.constant 40768 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 832 : index
    %taps = arith.constant 832 : index
    %kernel_w = arith.constant 832 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 5824 : index
    %step_w = arith.constant 832 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 15680 : index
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
          %x = memref.load %input[%address] : memref<407680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<26624xf32>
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
          memref.store %stored, %output[%store_address] : memref<15680xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_8(%src: memref<15680xf32>, %bias: memref<32xf32>, %dst: memref<15680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<15680xf32>
      %b = memref.load %bias[%c] : memref<32xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<15680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_35(%input: memref<15680xf32>, %weight: memref<102400xf32>, %output: memref<62720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1568 : index
    %batch_stride = arith.constant 1568 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 800 : index
    %taps = arith.constant 800 : index
    %kernel_w = arith.constant 160 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 224 : index
    %step_w = arith.constant 32 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 8 : index
    %extent_h = arith.constant 7 : index
    %shift_h = arith.constant 5 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 287 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 160 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 62720 : index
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
          %x = memref.load %input[%address] : memref<15680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<102400xf32>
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
          memref.store %stored, %output[%store_address] : memref<62720xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_9(%src: memref<62720xf32>, %bias: memref<128xf32>, %dst: memref<62720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<62720xf32>
      %b = memref.load %bias[%c] : memref<128xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<62720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_8(%x: memref<407680xf32>, %out: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %c2 = arith.constant 2 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c832 : index
      %pix = arith.divui %i, %c832 : index
      %ox = arith.remui %pix, %c7 : index
      %r1 = arith.divui %pix, %c7 : index
      %oy = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %b_h = arith.muli %b, %c7 : index
      %h0 = arith.muli %oy, %c1 : index
      %w0 = arith.muli %ox, %c1 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c8 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c6 : index
      %cy_0 = arith.remui %sy_0, %c7 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c7 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c8 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c6 : index
      %cx_0_0 = arith.remui %sx_0_0, %c7 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c832 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<407680xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c8 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c6 : index
      %cx_0_1 = arith.remui %sx_0_1, %c7 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c832 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<407680xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c8 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c6 : index
      %cx_0_2 = arith.remui %sx_0_2, %c7 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c832 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<407680xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c8 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c6 : index
      %cy_1 = arith.remui %sy_1, %c7 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c7 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c8 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c6 : index
      %cx_1_0 = arith.remui %sx_1_0, %c7 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c832 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<407680xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c8 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c6 : index
      %cx_1_1 = arith.remui %sx_1_1, %c7 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c832 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<407680xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c8 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c6 : index
      %cx_1_2 = arith.remui %sx_1_2, %c7 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c832 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<407680xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c8 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c6 : index
      %cy_2 = arith.remui %sy_2, %c7 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c7 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c8 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c6 : index
      %cx_2_0 = arith.remui %sx_2_0, %c7 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c832 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<407680xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c8 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c6 : index
      %cx_2_1 = arith.remui %sx_2_1, %c7 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c832 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<407680xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c8 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c6 : index
      %cx_2_2 = arith.remui %sx_2_2, %c7 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c832 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<407680xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<407680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_36(%input: memref<407680xf32>, %weight: memref<106496xf32>, %output: memref<62720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 40768 : index
    %batch_stride = arith.constant 40768 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 832 : index
    %taps = arith.constant 832 : index
    %kernel_w = arith.constant 832 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 5824 : index
    %step_w = arith.constant 832 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 62720 : index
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
          %x = memref.load %input[%address] : memref<407680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<106496xf32>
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
          memref.store %stored, %output[%store_address] : memref<62720xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_6(%in_0: memref<125440xf32>, %in_1: memref<156800xf32>, %in_2: memref<62720xf32>, %in_3: memref<62720xf32>, %dst: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c256 = arith.constant 256 : index
    %c576 = arith.constant 576 : index
    %c320 = arith.constant 320 : index
    %c64 = arith.constant 64 : index
    %c704 = arith.constant 704 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c832 : index
      %pix = arith.divui %i, %c832 : index
      %in_b_0 = arith.cmpi ult, %ch, %c256 : index
      %lc_0 = arith.remui %ch, %c256 : index
      %pb_0 = arith.muli %pix, %c256 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<125440xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c256 : index
      %lt_1 = arith.cmpi ult, %ch, %c576 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c64 : index
      %lc_1 = arith.remui %sh_1, %c320 : index
      %pb_1 = arith.muli %pix, %c320 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<156800xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c576 : index
      %lt_2 = arith.cmpi ult, %ch, %c704 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c64 : index
      %lc_2 = arith.remui %sh_2, %c128 : index
      %pb_2 = arith.muli %pix, %c128 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<62720xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c704 : index
      %lt_3 = arith.cmpi ult, %ch, %c832 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c64 : index
      %lc_3 = arith.remui %sh_3, %c128 : index
      %pb_3 = arith.muli %pix, %c128 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<62720xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<407680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_37(%input: memref<407680xf32>, %weight: memref<319488xf32>, %output: memref<188160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 40768 : index
    %batch_stride = arith.constant 40768 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 832 : index
    %taps = arith.constant 832 : index
    %kernel_w = arith.constant 832 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 5824 : index
    %step_w = arith.constant 832 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 188160 : index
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
          %x = memref.load %input[%address] : memref<407680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<319488xf32>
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
          memref.store %stored, %output[%store_address] : memref<188160xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_10(%src: memref<188160xf32>, %bias: memref<384xf32>, %dst: memref<188160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<188160xf32>
      %b = memref.load %bias[%c] : memref<384xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_14(%w: memref<159744xf32>, %out: memref<212992xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %c1 = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c832 : index
      %r = arith.divui %j, %c832 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c192 : index
      %oo = arith.remui %o, %c192 : index
      %oi = arith.muli %oo, %c832 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<159744xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<212992xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_reduce_17(%w: memref<125440xf32>, %bias: memref<192xf32>, %out: memref<94080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c192 : index
      %pix = arith.divui %i, %c192 : index
      %pn = arith.muli %pix, %c256 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<125440xf32>
      %bv = memref.load %bias[%c] : memref<192xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<94080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_3(%weight: memref<663552xf32>, %krsc: memref<663552xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 663552 : index
    %channels = arith.constant 192 : index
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
      %w = memref.load %weight[%index] : memref<663552xf32>
      memref.store %w, %krsc[%i] : memref<663552xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_38(%input: memref<94080xf32>, %weight: memref<663552xf32>, %output: memref<188160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 9408 : index
    %batch_stride = arith.constant 9408 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 1728 : index
    %taps = arith.constant 1728 : index
    %kernel_w = arith.constant 576 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 1344 : index
    %step_w = arith.constant 192 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 7 : index
    %extent_h = arith.constant 7 : index
    %shift_h = arith.constant 6 : index
    %pad_w = arith.constant 192 : index
    %limit_w = arith.constant 1535 : index
    %extent_w = arith.constant 1344 : index
    %shift_w = arith.constant 1152 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 188160 : index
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
          %x = memref.load %input[%address] : memref<94080xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<663552xf32>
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
          memref.store %stored, %output[%store_address] : memref<188160xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc_15(%w: memref<39936xf32>, %out: memref<53248xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c832 = arith.constant 832 : index
    %c1 = arith.constant 1 : index
    %c48 = arith.constant 48 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c832 : index
      %r = arith.divui %j, %c832 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c48 : index
      %oo = arith.remui %o, %c48 : index
      %oi = arith.muli %oo, %c832 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<39936xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<53248xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_39(%input: memref<407680xf32>, %weight: memref<53248xf32>, %output: memref<31360xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 40768 : index
    %batch_stride = arith.constant 40768 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 832 : index
    %taps = arith.constant 832 : index
    %kernel_w = arith.constant 832 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 5824 : index
    %step_w = arith.constant 832 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 31360 : index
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
          %x = memref.load %input[%address] : memref<407680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<53248xf32>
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
          memref.store %stored, %output[%store_address] : memref<31360xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_18(%w: memref<31360xf32>, %bias: memref<48xf32>, %out: memref<23520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c48 = arith.constant 48 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c48 : index
      %pix = arith.divui %i, %c48 : index
      %pn = arith.muli %pix, %c64 : index
      %src = arith.addi %pn, %c : index
      %v0 = memref.load %w[%src] : memref<31360xf32>
      %bv = memref.load %bias[%c] : memref<48xf32>
      %biased = arith.addf %v0, %bv : f32
      memref.store %biased, %out[%i] : memref<23520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_pad32_5(%x: memref<23520xf32>, %col: memref<595840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1216 = arith.constant 1216 : index
    %c1200 = arith.constant 1200 : index
    %c48 = arith.constant 48 : index
    %c5 = arith.constant 5 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c9 = arith.constant 9 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c1216 : index
      %pix = arith.divui %j, %c1216 : index
      %k_ok = arith.cmpi ult, %k, %c1200 : index
      %kc = arith.remui %k, %c1200 : index
      %ic = arith.remui %kc, %c48 : index
      %r0 = arith.divui %kc, %c48 : index
      %kw_i = arith.remui %r0, %c5 : index
      %kh_i = arith.divui %r0, %c5 : index
      %ox = arith.remui %pix, %c7 : index
      %r1 = arith.divui %pix, %c7 : index
      %oy = arith.remui %r1, %c7 : index
      %nb = arith.divui %r1, %c7 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c2 : index
      %hiy = arith.cmpi ult, %py, %c9 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c5 : index
      %iy = arith.remui %sy, %c7 : index
      %lox = arith.cmpi uge, %px, %c2 : index
      %hix = arith.cmpi ult, %px, %c9 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c5 : index
      %ix = arith.remui %sx, %c7 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %bh = arith.muli %nb, %c7 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c7 : index
      %in_pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %in_pix, %c48 : index
      %addr = arith.addi %pc, %ic : index
      %ld = memref.load %x[%addr] : memref<23520xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<595840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_pad32_8(%w: memref<153600xf32>, %out: memref<155648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1216 = arith.constant 1216 : index
    %c1200 = arith.constant 1200 : index
    %c48 = arith.constant 48 : index
    %c25 = arith.constant 25 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %k = arith.remui %j, %c1216 : index
      %o = arith.divui %j, %c1216 : index
      %k_ok = arith.cmpi ult, %k, %c1200 : index
      %kc = arith.remui %k, %c1200 : index
      %c = arith.remui %kc, %c48 : index
      %tap = arith.divui %kc, %c48 : index
      %oi = arith.muli %o, %c48 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c25 : index
      %addr = arith.addi %ot, %tap : index
      %wl = memref.load %w[%addr] : memref<153600xf32>
      %ws = arith.select %k_ok, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<155648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_40(%input: memref<595840xf32>, %weight: memref<155648xf32>, %output: memref<62720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 59584 : index
    %batch_stride = arith.constant 59584 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 1216 : index
    %taps = arith.constant 1216 : index
    %kernel_w = arith.constant 1216 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 8512 : index
    %step_w = arith.constant 1216 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 62720 : index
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
          %x = memref.load %input[%address] : memref<595840xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<155648xf32>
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
          memref.store %stored, %output[%store_address] : memref<62720xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_7(%in_0: memref<188160xf32>, %in_1: memref<188160xf32>, %in_2: memref<62720xf32>, %in_3: memref<62720xf32>, %dst: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c384 = arith.constant 384 : index
    %c768 = arith.constant 768 : index
    %c896 = arith.constant 896 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c1024 : index
      %pix = arith.divui %i, %c1024 : index
      %in_b_0 = arith.cmpi ult, %ch, %c384 : index
      %lc_0 = arith.remui %ch, %c384 : index
      %pb_0 = arith.muli %pix, %c384 : index
      %addr_0 = arith.addi %pb_0, %lc_0 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<188160xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch, %c384 : index
      %lt_1 = arith.cmpi ult, %ch, %c768 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh_1 = arith.addi %ch, %c0 : index
      %lc_1 = arith.remui %sh_1, %c384 : index
      %pb_1 = arith.muli %pix, %c384 : index
      %addr_1 = arith.addi %pb_1, %lc_1 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<188160xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      %ge_2 = arith.cmpi uge, %ch, %c768 : index
      %lt_2 = arith.cmpi ult, %ch, %c896 : index
      %in_b_2 = arith.andi %ge_2, %lt_2 : i1
      %sh_2 = arith.addi %ch, %c0 : index
      %lc_2 = arith.remui %sh_2, %c128 : index
      %pb_2 = arith.muli %pix, %c128 : index
      %addr_2 = arith.addi %pb_2, %lc_2 : index
      %v_2 = memref.load %in_2[%addr_2] : memref<62720xf32>
      %cur_2 = arith.select %in_b_2, %v_2, %cur_1 : f32
      %ge_3 = arith.cmpi uge, %ch, %c896 : index
      %lt_3 = arith.cmpi ult, %ch, %c1024 : index
      %in_b_3 = arith.andi %ge_3, %lt_3 : i1
      %sh_3 = arith.addi %ch, %c0 : index
      %lc_3 = arith.remui %sh_3, %c128 : index
      %pb_3 = arith.muli %pix, %c128 : index
      %addr_3 = arith.addi %pb_3, %lc_3 : index
      %v_3 = memref.load %in_3[%addr_3] : memref<62720xf32>
      %cur_3 = arith.select %in_b_3, %v_3, %cur_2 : f32
      memref.store %cur_3, %dst[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<501760xf32>, %dst: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 49 : index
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
      %v = memref.load %src[%s_idx] : memref<501760xf32>
      memref.store %v, %dst[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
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
    %steps = arith.constant 8 : index
    %step_pitch = arith.constant 128 : index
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
    %column32 = arith.constant 32 : index
    %column33 = arith.constant 33 : index
    %column34 = arith.constant 34 : index
    %column35 = arith.constant 35 : index
    %column36 = arith.constant 36 : index
    %column37 = arith.constant 37 : index
    %column38 = arith.constant 38 : index
    %column39 = arith.constant 39 : index
    %column40 = arith.constant 40 : index
    %column41 = arith.constant 41 : index
    %column42 = arith.constant 42 : index
    %column43 = arith.constant 43 : index
    %column44 = arith.constant 44 : index
    %column45 = arith.constant 45 : index
    %column46 = arith.constant 46 : index
    %column47 = arith.constant 47 : index
    %column48 = arith.constant 48 : index
    %column49 = arith.constant 49 : index
    %column50 = arith.constant 50 : index
    %column51 = arith.constant 51 : index
    %column52 = arith.constant 52 : index
    %column53 = arith.constant 53 : index
    %column54 = arith.constant 54 : index
    %column55 = arith.constant 55 : index
    %column56 = arith.constant 56 : index
    %column57 = arith.constant 57 : index
    %column58 = arith.constant 58 : index
    %column59 = arith.constant 59 : index
    %column60 = arith.constant 60 : index
    %column61 = arith.constant 61 : index
    %column62 = arith.constant 62 : index
    %column63 = arith.constant 63 : index
    %column64 = arith.constant 64 : index
    %column65 = arith.constant 65 : index
    %column66 = arith.constant 66 : index
    %column67 = arith.constant 67 : index
    %column68 = arith.constant 68 : index
    %column69 = arith.constant 69 : index
    %column70 = arith.constant 70 : index
    %column71 = arith.constant 71 : index
    %column72 = arith.constant 72 : index
    %column73 = arith.constant 73 : index
    %column74 = arith.constant 74 : index
    %column75 = arith.constant 75 : index
    %column76 = arith.constant 76 : index
    %column77 = arith.constant 77 : index
    %column78 = arith.constant 78 : index
    %column79 = arith.constant 79 : index
    %column80 = arith.constant 80 : index
    %column81 = arith.constant 81 : index
    %column82 = arith.constant 82 : index
    %column83 = arith.constant 83 : index
    %column84 = arith.constant 84 : index
    %column85 = arith.constant 85 : index
    %column86 = arith.constant 86 : index
    %column87 = arith.constant 87 : index
    %column88 = arith.constant 88 : index
    %column89 = arith.constant 89 : index
    %column90 = arith.constant 90 : index
    %column91 = arith.constant 91 : index
    %column92 = arith.constant 92 : index
    %column93 = arith.constant 93 : index
    %column94 = arith.constant 94 : index
    %column95 = arith.constant 95 : index
    %column96 = arith.constant 96 : index
    %column97 = arith.constant 97 : index
    %column98 = arith.constant 98 : index
    %column99 = arith.constant 99 : index
    %column100 = arith.constant 100 : index
    %column101 = arith.constant 101 : index
    %column102 = arith.constant 102 : index
    %column103 = arith.constant 103 : index
    %column104 = arith.constant 104 : index
    %column105 = arith.constant 105 : index
    %column106 = arith.constant 106 : index
    %column107 = arith.constant 107 : index
    %column108 = arith.constant 108 : index
    %column109 = arith.constant 109 : index
    %column110 = arith.constant 110 : index
    %column111 = arith.constant 111 : index
    %column112 = arith.constant 112 : index
    %column113 = arith.constant 113 : index
    %column114 = arith.constant 114 : index
    %column115 = arith.constant 115 : index
    %column116 = arith.constant 116 : index
    %column117 = arith.constant 117 : index
    %column118 = arith.constant 118 : index
    %column119 = arith.constant 119 : index
    %column120 = arith.constant 120 : index
    %column121 = arith.constant 121 : index
    %column122 = arith.constant 122 : index
    %column123 = arith.constant 123 : index
    %column124 = arith.constant 124 : index
    %column125 = arith.constant 125 : index
    %column126 = arith.constant 126 : index
    %column127 = arith.constant 127 : index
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
          %xi1 = arith.addi %x_step, %column1 : index
          %wi1 = arith.addi %w_step, %column1 : index
          %xv1 = memref.load %x[%xi1] : memref<10240xf32>
          %wv1 = memref.load %w[%wi1] : memref<1024000xf32>
          %sum1 = math.fma %xv1, %wv1, %sum0 : f32
          %xi2 = arith.addi %x_step, %column2 : index
          %wi2 = arith.addi %w_step, %column2 : index
          %xv2 = memref.load %x[%xi2] : memref<10240xf32>
          %wv2 = memref.load %w[%wi2] : memref<1024000xf32>
          %sum2 = math.fma %xv2, %wv2, %sum1 : f32
          %xi3 = arith.addi %x_step, %column3 : index
          %wi3 = arith.addi %w_step, %column3 : index
          %xv3 = memref.load %x[%xi3] : memref<10240xf32>
          %wv3 = memref.load %w[%wi3] : memref<1024000xf32>
          %sum3 = math.fma %xv3, %wv3, %sum2 : f32
          %first0 = arith.cmpi eq, %column0, %zero : index
          %bsel0 = arith.select %first0, %bv, %initial : f32
          %xi4 = arith.addi %x_step, %column4 : index
          %wi4 = arith.addi %w_step, %column4 : index
          %xv4 = memref.load %x[%xi4] : memref<10240xf32>
          %wv4 = memref.load %w[%wi4] : memref<1024000xf32>
          %sum4 = math.fma %xv4, %wv4, %acc1 : f32
          %xi5 = arith.addi %x_step, %column5 : index
          %wi5 = arith.addi %w_step, %column5 : index
          %xv5 = memref.load %x[%xi5] : memref<10240xf32>
          %wv5 = memref.load %w[%wi5] : memref<1024000xf32>
          %sum5 = math.fma %xv5, %wv5, %sum4 : f32
          %xi6 = arith.addi %x_step, %column6 : index
          %wi6 = arith.addi %w_step, %column6 : index
          %xv6 = memref.load %x[%xi6] : memref<10240xf32>
          %wv6 = memref.load %w[%wi6] : memref<1024000xf32>
          %sum6 = math.fma %xv6, %wv6, %sum5 : f32
          %xi7 = arith.addi %x_step, %column7 : index
          %wi7 = arith.addi %w_step, %column7 : index
          %xv7 = memref.load %x[%xi7] : memref<10240xf32>
          %wv7 = memref.load %w[%wi7] : memref<1024000xf32>
          %sum7 = math.fma %xv7, %wv7, %sum6 : f32
          %first1 = arith.cmpi eq, %column4, %zero : index
          %bsel1 = arith.select %first1, %bv, %initial : f32
          %xi8 = arith.addi %x_step, %column8 : index
          %wi8 = arith.addi %w_step, %column8 : index
          %xv8 = memref.load %x[%xi8] : memref<10240xf32>
          %wv8 = memref.load %w[%wi8] : memref<1024000xf32>
          %sum8 = math.fma %xv8, %wv8, %acc2 : f32
          %xi9 = arith.addi %x_step, %column9 : index
          %wi9 = arith.addi %w_step, %column9 : index
          %xv9 = memref.load %x[%xi9] : memref<10240xf32>
          %wv9 = memref.load %w[%wi9] : memref<1024000xf32>
          %sum9 = math.fma %xv9, %wv9, %sum8 : f32
          %xi10 = arith.addi %x_step, %column10 : index
          %wi10 = arith.addi %w_step, %column10 : index
          %xv10 = memref.load %x[%xi10] : memref<10240xf32>
          %wv10 = memref.load %w[%wi10] : memref<1024000xf32>
          %sum10 = math.fma %xv10, %wv10, %sum9 : f32
          %xi11 = arith.addi %x_step, %column11 : index
          %wi11 = arith.addi %w_step, %column11 : index
          %xv11 = memref.load %x[%xi11] : memref<10240xf32>
          %wv11 = memref.load %w[%wi11] : memref<1024000xf32>
          %sum11 = math.fma %xv11, %wv11, %sum10 : f32
          %first2 = arith.cmpi eq, %column8, %zero : index
          %bsel2 = arith.select %first2, %bv, %initial : f32
          %xi12 = arith.addi %x_step, %column12 : index
          %wi12 = arith.addi %w_step, %column12 : index
          %xv12 = memref.load %x[%xi12] : memref<10240xf32>
          %wv12 = memref.load %w[%wi12] : memref<1024000xf32>
          %sum12 = math.fma %xv12, %wv12, %acc3 : f32
          %xi13 = arith.addi %x_step, %column13 : index
          %wi13 = arith.addi %w_step, %column13 : index
          %xv13 = memref.load %x[%xi13] : memref<10240xf32>
          %wv13 = memref.load %w[%wi13] : memref<1024000xf32>
          %sum13 = math.fma %xv13, %wv13, %sum12 : f32
          %xi14 = arith.addi %x_step, %column14 : index
          %wi14 = arith.addi %w_step, %column14 : index
          %xv14 = memref.load %x[%xi14] : memref<10240xf32>
          %wv14 = memref.load %w[%wi14] : memref<1024000xf32>
          %sum14 = math.fma %xv14, %wv14, %sum13 : f32
          %xi15 = arith.addi %x_step, %column15 : index
          %wi15 = arith.addi %w_step, %column15 : index
          %xv15 = memref.load %x[%xi15] : memref<10240xf32>
          %wv15 = memref.load %w[%wi15] : memref<1024000xf32>
          %sum15 = math.fma %xv15, %wv15, %sum14 : f32
          %first3 = arith.cmpi eq, %column12, %zero : index
          %bsel3 = arith.select %first3, %bv, %initial : f32
          %xi16 = arith.addi %x_step, %column16 : index
          %wi16 = arith.addi %w_step, %column16 : index
          %xv16 = memref.load %x[%xi16] : memref<10240xf32>
          %wv16 = memref.load %w[%wi16] : memref<1024000xf32>
          %sum16 = math.fma %xv16, %wv16, %acc4 : f32
          %xi17 = arith.addi %x_step, %column17 : index
          %wi17 = arith.addi %w_step, %column17 : index
          %xv17 = memref.load %x[%xi17] : memref<10240xf32>
          %wv17 = memref.load %w[%wi17] : memref<1024000xf32>
          %sum17 = math.fma %xv17, %wv17, %sum16 : f32
          %xi18 = arith.addi %x_step, %column18 : index
          %wi18 = arith.addi %w_step, %column18 : index
          %xv18 = memref.load %x[%xi18] : memref<10240xf32>
          %wv18 = memref.load %w[%wi18] : memref<1024000xf32>
          %sum18 = math.fma %xv18, %wv18, %sum17 : f32
          %xi19 = arith.addi %x_step, %column19 : index
          %wi19 = arith.addi %w_step, %column19 : index
          %xv19 = memref.load %x[%xi19] : memref<10240xf32>
          %wv19 = memref.load %w[%wi19] : memref<1024000xf32>
          %sum19 = math.fma %xv19, %wv19, %sum18 : f32
          %first4 = arith.cmpi eq, %column16, %zero : index
          %bsel4 = arith.select %first4, %bv, %initial : f32
          %xi20 = arith.addi %x_step, %column20 : index
          %wi20 = arith.addi %w_step, %column20 : index
          %xv20 = memref.load %x[%xi20] : memref<10240xf32>
          %wv20 = memref.load %w[%wi20] : memref<1024000xf32>
          %sum20 = math.fma %xv20, %wv20, %acc5 : f32
          %xi21 = arith.addi %x_step, %column21 : index
          %wi21 = arith.addi %w_step, %column21 : index
          %xv21 = memref.load %x[%xi21] : memref<10240xf32>
          %wv21 = memref.load %w[%wi21] : memref<1024000xf32>
          %sum21 = math.fma %xv21, %wv21, %sum20 : f32
          %xi22 = arith.addi %x_step, %column22 : index
          %wi22 = arith.addi %w_step, %column22 : index
          %xv22 = memref.load %x[%xi22] : memref<10240xf32>
          %wv22 = memref.load %w[%wi22] : memref<1024000xf32>
          %sum22 = math.fma %xv22, %wv22, %sum21 : f32
          %xi23 = arith.addi %x_step, %column23 : index
          %wi23 = arith.addi %w_step, %column23 : index
          %xv23 = memref.load %x[%xi23] : memref<10240xf32>
          %wv23 = memref.load %w[%wi23] : memref<1024000xf32>
          %sum23 = math.fma %xv23, %wv23, %sum22 : f32
          %first5 = arith.cmpi eq, %column20, %zero : index
          %bsel5 = arith.select %first5, %bv, %initial : f32
          %xi24 = arith.addi %x_step, %column24 : index
          %wi24 = arith.addi %w_step, %column24 : index
          %xv24 = memref.load %x[%xi24] : memref<10240xf32>
          %wv24 = memref.load %w[%wi24] : memref<1024000xf32>
          %sum24 = math.fma %xv24, %wv24, %acc6 : f32
          %xi25 = arith.addi %x_step, %column25 : index
          %wi25 = arith.addi %w_step, %column25 : index
          %xv25 = memref.load %x[%xi25] : memref<10240xf32>
          %wv25 = memref.load %w[%wi25] : memref<1024000xf32>
          %sum25 = math.fma %xv25, %wv25, %sum24 : f32
          %xi26 = arith.addi %x_step, %column26 : index
          %wi26 = arith.addi %w_step, %column26 : index
          %xv26 = memref.load %x[%xi26] : memref<10240xf32>
          %wv26 = memref.load %w[%wi26] : memref<1024000xf32>
          %sum26 = math.fma %xv26, %wv26, %sum25 : f32
          %xi27 = arith.addi %x_step, %column27 : index
          %wi27 = arith.addi %w_step, %column27 : index
          %xv27 = memref.load %x[%xi27] : memref<10240xf32>
          %wv27 = memref.load %w[%wi27] : memref<1024000xf32>
          %sum27 = math.fma %xv27, %wv27, %sum26 : f32
          %first6 = arith.cmpi eq, %column24, %zero : index
          %bsel6 = arith.select %first6, %bv, %initial : f32
          %xi28 = arith.addi %x_step, %column28 : index
          %wi28 = arith.addi %w_step, %column28 : index
          %xv28 = memref.load %x[%xi28] : memref<10240xf32>
          %wv28 = memref.load %w[%wi28] : memref<1024000xf32>
          %sum28 = math.fma %xv28, %wv28, %acc7 : f32
          %xi29 = arith.addi %x_step, %column29 : index
          %wi29 = arith.addi %w_step, %column29 : index
          %xv29 = memref.load %x[%xi29] : memref<10240xf32>
          %wv29 = memref.load %w[%wi29] : memref<1024000xf32>
          %sum29 = math.fma %xv29, %wv29, %sum28 : f32
          %xi30 = arith.addi %x_step, %column30 : index
          %wi30 = arith.addi %w_step, %column30 : index
          %xv30 = memref.load %x[%xi30] : memref<10240xf32>
          %wv30 = memref.load %w[%wi30] : memref<1024000xf32>
          %sum30 = math.fma %xv30, %wv30, %sum29 : f32
          %xi31 = arith.addi %x_step, %column31 : index
          %wi31 = arith.addi %w_step, %column31 : index
          %xv31 = memref.load %x[%xi31] : memref<10240xf32>
          %wv31 = memref.load %w[%wi31] : memref<1024000xf32>
          %sum31 = math.fma %xv31, %wv31, %sum30 : f32
          %first7 = arith.cmpi eq, %column28, %zero : index
          %bsel7 = arith.select %first7, %bv, %initial : f32
          %xi32 = arith.addi %x_step, %column32 : index
          %wi32 = arith.addi %w_step, %column32 : index
          %xv32 = memref.load %x[%xi32] : memref<10240xf32>
          %wv32 = memref.load %w[%wi32] : memref<1024000xf32>
          %sum32 = math.fma %xv32, %wv32, %acc8 : f32
          %xi33 = arith.addi %x_step, %column33 : index
          %wi33 = arith.addi %w_step, %column33 : index
          %xv33 = memref.load %x[%xi33] : memref<10240xf32>
          %wv33 = memref.load %w[%wi33] : memref<1024000xf32>
          %sum33 = math.fma %xv33, %wv33, %sum32 : f32
          %xi34 = arith.addi %x_step, %column34 : index
          %wi34 = arith.addi %w_step, %column34 : index
          %xv34 = memref.load %x[%xi34] : memref<10240xf32>
          %wv34 = memref.load %w[%wi34] : memref<1024000xf32>
          %sum34 = math.fma %xv34, %wv34, %sum33 : f32
          %xi35 = arith.addi %x_step, %column35 : index
          %wi35 = arith.addi %w_step, %column35 : index
          %xv35 = memref.load %x[%xi35] : memref<10240xf32>
          %wv35 = memref.load %w[%wi35] : memref<1024000xf32>
          %sum35 = math.fma %xv35, %wv35, %sum34 : f32
          %first8 = arith.cmpi eq, %column32, %zero : index
          %bsel8 = arith.select %first8, %bv, %initial : f32
          %xi36 = arith.addi %x_step, %column36 : index
          %wi36 = arith.addi %w_step, %column36 : index
          %xv36 = memref.load %x[%xi36] : memref<10240xf32>
          %wv36 = memref.load %w[%wi36] : memref<1024000xf32>
          %sum36 = math.fma %xv36, %wv36, %acc9 : f32
          %xi37 = arith.addi %x_step, %column37 : index
          %wi37 = arith.addi %w_step, %column37 : index
          %xv37 = memref.load %x[%xi37] : memref<10240xf32>
          %wv37 = memref.load %w[%wi37] : memref<1024000xf32>
          %sum37 = math.fma %xv37, %wv37, %sum36 : f32
          %xi38 = arith.addi %x_step, %column38 : index
          %wi38 = arith.addi %w_step, %column38 : index
          %xv38 = memref.load %x[%xi38] : memref<10240xf32>
          %wv38 = memref.load %w[%wi38] : memref<1024000xf32>
          %sum38 = math.fma %xv38, %wv38, %sum37 : f32
          %xi39 = arith.addi %x_step, %column39 : index
          %wi39 = arith.addi %w_step, %column39 : index
          %xv39 = memref.load %x[%xi39] : memref<10240xf32>
          %wv39 = memref.load %w[%wi39] : memref<1024000xf32>
          %sum39 = math.fma %xv39, %wv39, %sum38 : f32
          %first9 = arith.cmpi eq, %column36, %zero : index
          %bsel9 = arith.select %first9, %bv, %initial : f32
          %xi40 = arith.addi %x_step, %column40 : index
          %wi40 = arith.addi %w_step, %column40 : index
          %xv40 = memref.load %x[%xi40] : memref<10240xf32>
          %wv40 = memref.load %w[%wi40] : memref<1024000xf32>
          %sum40 = math.fma %xv40, %wv40, %acc10 : f32
          %xi41 = arith.addi %x_step, %column41 : index
          %wi41 = arith.addi %w_step, %column41 : index
          %xv41 = memref.load %x[%xi41] : memref<10240xf32>
          %wv41 = memref.load %w[%wi41] : memref<1024000xf32>
          %sum41 = math.fma %xv41, %wv41, %sum40 : f32
          %xi42 = arith.addi %x_step, %column42 : index
          %wi42 = arith.addi %w_step, %column42 : index
          %xv42 = memref.load %x[%xi42] : memref<10240xf32>
          %wv42 = memref.load %w[%wi42] : memref<1024000xf32>
          %sum42 = math.fma %xv42, %wv42, %sum41 : f32
          %xi43 = arith.addi %x_step, %column43 : index
          %wi43 = arith.addi %w_step, %column43 : index
          %xv43 = memref.load %x[%xi43] : memref<10240xf32>
          %wv43 = memref.load %w[%wi43] : memref<1024000xf32>
          %sum43 = math.fma %xv43, %wv43, %sum42 : f32
          %first10 = arith.cmpi eq, %column40, %zero : index
          %bsel10 = arith.select %first10, %bv, %initial : f32
          %xi44 = arith.addi %x_step, %column44 : index
          %wi44 = arith.addi %w_step, %column44 : index
          %xv44 = memref.load %x[%xi44] : memref<10240xf32>
          %wv44 = memref.load %w[%wi44] : memref<1024000xf32>
          %sum44 = math.fma %xv44, %wv44, %acc11 : f32
          %xi45 = arith.addi %x_step, %column45 : index
          %wi45 = arith.addi %w_step, %column45 : index
          %xv45 = memref.load %x[%xi45] : memref<10240xf32>
          %wv45 = memref.load %w[%wi45] : memref<1024000xf32>
          %sum45 = math.fma %xv45, %wv45, %sum44 : f32
          %xi46 = arith.addi %x_step, %column46 : index
          %wi46 = arith.addi %w_step, %column46 : index
          %xv46 = memref.load %x[%xi46] : memref<10240xf32>
          %wv46 = memref.load %w[%wi46] : memref<1024000xf32>
          %sum46 = math.fma %xv46, %wv46, %sum45 : f32
          %xi47 = arith.addi %x_step, %column47 : index
          %wi47 = arith.addi %w_step, %column47 : index
          %xv47 = memref.load %x[%xi47] : memref<10240xf32>
          %wv47 = memref.load %w[%wi47] : memref<1024000xf32>
          %sum47 = math.fma %xv47, %wv47, %sum46 : f32
          %first11 = arith.cmpi eq, %column44, %zero : index
          %bsel11 = arith.select %first11, %bv, %initial : f32
          %xi48 = arith.addi %x_step, %column48 : index
          %wi48 = arith.addi %w_step, %column48 : index
          %xv48 = memref.load %x[%xi48] : memref<10240xf32>
          %wv48 = memref.load %w[%wi48] : memref<1024000xf32>
          %sum48 = math.fma %xv48, %wv48, %acc12 : f32
          %xi49 = arith.addi %x_step, %column49 : index
          %wi49 = arith.addi %w_step, %column49 : index
          %xv49 = memref.load %x[%xi49] : memref<10240xf32>
          %wv49 = memref.load %w[%wi49] : memref<1024000xf32>
          %sum49 = math.fma %xv49, %wv49, %sum48 : f32
          %xi50 = arith.addi %x_step, %column50 : index
          %wi50 = arith.addi %w_step, %column50 : index
          %xv50 = memref.load %x[%xi50] : memref<10240xf32>
          %wv50 = memref.load %w[%wi50] : memref<1024000xf32>
          %sum50 = math.fma %xv50, %wv50, %sum49 : f32
          %xi51 = arith.addi %x_step, %column51 : index
          %wi51 = arith.addi %w_step, %column51 : index
          %xv51 = memref.load %x[%xi51] : memref<10240xf32>
          %wv51 = memref.load %w[%wi51] : memref<1024000xf32>
          %sum51 = math.fma %xv51, %wv51, %sum50 : f32
          %first12 = arith.cmpi eq, %column48, %zero : index
          %bsel12 = arith.select %first12, %bv, %initial : f32
          %xi52 = arith.addi %x_step, %column52 : index
          %wi52 = arith.addi %w_step, %column52 : index
          %xv52 = memref.load %x[%xi52] : memref<10240xf32>
          %wv52 = memref.load %w[%wi52] : memref<1024000xf32>
          %sum52 = math.fma %xv52, %wv52, %acc13 : f32
          %xi53 = arith.addi %x_step, %column53 : index
          %wi53 = arith.addi %w_step, %column53 : index
          %xv53 = memref.load %x[%xi53] : memref<10240xf32>
          %wv53 = memref.load %w[%wi53] : memref<1024000xf32>
          %sum53 = math.fma %xv53, %wv53, %sum52 : f32
          %xi54 = arith.addi %x_step, %column54 : index
          %wi54 = arith.addi %w_step, %column54 : index
          %xv54 = memref.load %x[%xi54] : memref<10240xf32>
          %wv54 = memref.load %w[%wi54] : memref<1024000xf32>
          %sum54 = math.fma %xv54, %wv54, %sum53 : f32
          %xi55 = arith.addi %x_step, %column55 : index
          %wi55 = arith.addi %w_step, %column55 : index
          %xv55 = memref.load %x[%xi55] : memref<10240xf32>
          %wv55 = memref.load %w[%wi55] : memref<1024000xf32>
          %sum55 = math.fma %xv55, %wv55, %sum54 : f32
          %first13 = arith.cmpi eq, %column52, %zero : index
          %bsel13 = arith.select %first13, %bv, %initial : f32
          %xi56 = arith.addi %x_step, %column56 : index
          %wi56 = arith.addi %w_step, %column56 : index
          %xv56 = memref.load %x[%xi56] : memref<10240xf32>
          %wv56 = memref.load %w[%wi56] : memref<1024000xf32>
          %sum56 = math.fma %xv56, %wv56, %acc14 : f32
          %xi57 = arith.addi %x_step, %column57 : index
          %wi57 = arith.addi %w_step, %column57 : index
          %xv57 = memref.load %x[%xi57] : memref<10240xf32>
          %wv57 = memref.load %w[%wi57] : memref<1024000xf32>
          %sum57 = math.fma %xv57, %wv57, %sum56 : f32
          %xi58 = arith.addi %x_step, %column58 : index
          %wi58 = arith.addi %w_step, %column58 : index
          %xv58 = memref.load %x[%xi58] : memref<10240xf32>
          %wv58 = memref.load %w[%wi58] : memref<1024000xf32>
          %sum58 = math.fma %xv58, %wv58, %sum57 : f32
          %xi59 = arith.addi %x_step, %column59 : index
          %wi59 = arith.addi %w_step, %column59 : index
          %xv59 = memref.load %x[%xi59] : memref<10240xf32>
          %wv59 = memref.load %w[%wi59] : memref<1024000xf32>
          %sum59 = math.fma %xv59, %wv59, %sum58 : f32
          %first14 = arith.cmpi eq, %column56, %zero : index
          %bsel14 = arith.select %first14, %bv, %initial : f32
          %xi60 = arith.addi %x_step, %column60 : index
          %wi60 = arith.addi %w_step, %column60 : index
          %xv60 = memref.load %x[%xi60] : memref<10240xf32>
          %wv60 = memref.load %w[%wi60] : memref<1024000xf32>
          %sum60 = math.fma %xv60, %wv60, %acc15 : f32
          %xi61 = arith.addi %x_step, %column61 : index
          %wi61 = arith.addi %w_step, %column61 : index
          %xv61 = memref.load %x[%xi61] : memref<10240xf32>
          %wv61 = memref.load %w[%wi61] : memref<1024000xf32>
          %sum61 = math.fma %xv61, %wv61, %sum60 : f32
          %xi62 = arith.addi %x_step, %column62 : index
          %wi62 = arith.addi %w_step, %column62 : index
          %xv62 = memref.load %x[%xi62] : memref<10240xf32>
          %wv62 = memref.load %w[%wi62] : memref<1024000xf32>
          %sum62 = math.fma %xv62, %wv62, %sum61 : f32
          %xi63 = arith.addi %x_step, %column63 : index
          %wi63 = arith.addi %w_step, %column63 : index
          %xv63 = memref.load %x[%xi63] : memref<10240xf32>
          %wv63 = memref.load %w[%wi63] : memref<1024000xf32>
          %sum63 = math.fma %xv63, %wv63, %sum62 : f32
          %first15 = arith.cmpi eq, %column60, %zero : index
          %bsel15 = arith.select %first15, %bv, %initial : f32
          %xi64 = arith.addi %x_step, %column64 : index
          %wi64 = arith.addi %w_step, %column64 : index
          %xv64 = memref.load %x[%xi64] : memref<10240xf32>
          %wv64 = memref.load %w[%wi64] : memref<1024000xf32>
          %sum64 = math.fma %xv64, %wv64, %acc16 : f32
          %xi65 = arith.addi %x_step, %column65 : index
          %wi65 = arith.addi %w_step, %column65 : index
          %xv65 = memref.load %x[%xi65] : memref<10240xf32>
          %wv65 = memref.load %w[%wi65] : memref<1024000xf32>
          %sum65 = math.fma %xv65, %wv65, %sum64 : f32
          %xi66 = arith.addi %x_step, %column66 : index
          %wi66 = arith.addi %w_step, %column66 : index
          %xv66 = memref.load %x[%xi66] : memref<10240xf32>
          %wv66 = memref.load %w[%wi66] : memref<1024000xf32>
          %sum66 = math.fma %xv66, %wv66, %sum65 : f32
          %xi67 = arith.addi %x_step, %column67 : index
          %wi67 = arith.addi %w_step, %column67 : index
          %xv67 = memref.load %x[%xi67] : memref<10240xf32>
          %wv67 = memref.load %w[%wi67] : memref<1024000xf32>
          %sum67 = math.fma %xv67, %wv67, %sum66 : f32
          %first16 = arith.cmpi eq, %column64, %zero : index
          %bsel16 = arith.select %first16, %bv, %initial : f32
          %xi68 = arith.addi %x_step, %column68 : index
          %wi68 = arith.addi %w_step, %column68 : index
          %xv68 = memref.load %x[%xi68] : memref<10240xf32>
          %wv68 = memref.load %w[%wi68] : memref<1024000xf32>
          %sum68 = math.fma %xv68, %wv68, %acc17 : f32
          %xi69 = arith.addi %x_step, %column69 : index
          %wi69 = arith.addi %w_step, %column69 : index
          %xv69 = memref.load %x[%xi69] : memref<10240xf32>
          %wv69 = memref.load %w[%wi69] : memref<1024000xf32>
          %sum69 = math.fma %xv69, %wv69, %sum68 : f32
          %xi70 = arith.addi %x_step, %column70 : index
          %wi70 = arith.addi %w_step, %column70 : index
          %xv70 = memref.load %x[%xi70] : memref<10240xf32>
          %wv70 = memref.load %w[%wi70] : memref<1024000xf32>
          %sum70 = math.fma %xv70, %wv70, %sum69 : f32
          %xi71 = arith.addi %x_step, %column71 : index
          %wi71 = arith.addi %w_step, %column71 : index
          %xv71 = memref.load %x[%xi71] : memref<10240xf32>
          %wv71 = memref.load %w[%wi71] : memref<1024000xf32>
          %sum71 = math.fma %xv71, %wv71, %sum70 : f32
          %first17 = arith.cmpi eq, %column68, %zero : index
          %bsel17 = arith.select %first17, %bv, %initial : f32
          %xi72 = arith.addi %x_step, %column72 : index
          %wi72 = arith.addi %w_step, %column72 : index
          %xv72 = memref.load %x[%xi72] : memref<10240xf32>
          %wv72 = memref.load %w[%wi72] : memref<1024000xf32>
          %sum72 = math.fma %xv72, %wv72, %acc18 : f32
          %xi73 = arith.addi %x_step, %column73 : index
          %wi73 = arith.addi %w_step, %column73 : index
          %xv73 = memref.load %x[%xi73] : memref<10240xf32>
          %wv73 = memref.load %w[%wi73] : memref<1024000xf32>
          %sum73 = math.fma %xv73, %wv73, %sum72 : f32
          %xi74 = arith.addi %x_step, %column74 : index
          %wi74 = arith.addi %w_step, %column74 : index
          %xv74 = memref.load %x[%xi74] : memref<10240xf32>
          %wv74 = memref.load %w[%wi74] : memref<1024000xf32>
          %sum74 = math.fma %xv74, %wv74, %sum73 : f32
          %xi75 = arith.addi %x_step, %column75 : index
          %wi75 = arith.addi %w_step, %column75 : index
          %xv75 = memref.load %x[%xi75] : memref<10240xf32>
          %wv75 = memref.load %w[%wi75] : memref<1024000xf32>
          %sum75 = math.fma %xv75, %wv75, %sum74 : f32
          %first18 = arith.cmpi eq, %column72, %zero : index
          %bsel18 = arith.select %first18, %bv, %initial : f32
          %xi76 = arith.addi %x_step, %column76 : index
          %wi76 = arith.addi %w_step, %column76 : index
          %xv76 = memref.load %x[%xi76] : memref<10240xf32>
          %wv76 = memref.load %w[%wi76] : memref<1024000xf32>
          %sum76 = math.fma %xv76, %wv76, %acc19 : f32
          %xi77 = arith.addi %x_step, %column77 : index
          %wi77 = arith.addi %w_step, %column77 : index
          %xv77 = memref.load %x[%xi77] : memref<10240xf32>
          %wv77 = memref.load %w[%wi77] : memref<1024000xf32>
          %sum77 = math.fma %xv77, %wv77, %sum76 : f32
          %xi78 = arith.addi %x_step, %column78 : index
          %wi78 = arith.addi %w_step, %column78 : index
          %xv78 = memref.load %x[%xi78] : memref<10240xf32>
          %wv78 = memref.load %w[%wi78] : memref<1024000xf32>
          %sum78 = math.fma %xv78, %wv78, %sum77 : f32
          %xi79 = arith.addi %x_step, %column79 : index
          %wi79 = arith.addi %w_step, %column79 : index
          %xv79 = memref.load %x[%xi79] : memref<10240xf32>
          %wv79 = memref.load %w[%wi79] : memref<1024000xf32>
          %sum79 = math.fma %xv79, %wv79, %sum78 : f32
          %first19 = arith.cmpi eq, %column76, %zero : index
          %bsel19 = arith.select %first19, %bv, %initial : f32
          %xi80 = arith.addi %x_step, %column80 : index
          %wi80 = arith.addi %w_step, %column80 : index
          %xv80 = memref.load %x[%xi80] : memref<10240xf32>
          %wv80 = memref.load %w[%wi80] : memref<1024000xf32>
          %sum80 = math.fma %xv80, %wv80, %acc20 : f32
          %xi81 = arith.addi %x_step, %column81 : index
          %wi81 = arith.addi %w_step, %column81 : index
          %xv81 = memref.load %x[%xi81] : memref<10240xf32>
          %wv81 = memref.load %w[%wi81] : memref<1024000xf32>
          %sum81 = math.fma %xv81, %wv81, %sum80 : f32
          %xi82 = arith.addi %x_step, %column82 : index
          %wi82 = arith.addi %w_step, %column82 : index
          %xv82 = memref.load %x[%xi82] : memref<10240xf32>
          %wv82 = memref.load %w[%wi82] : memref<1024000xf32>
          %sum82 = math.fma %xv82, %wv82, %sum81 : f32
          %xi83 = arith.addi %x_step, %column83 : index
          %wi83 = arith.addi %w_step, %column83 : index
          %xv83 = memref.load %x[%xi83] : memref<10240xf32>
          %wv83 = memref.load %w[%wi83] : memref<1024000xf32>
          %sum83 = math.fma %xv83, %wv83, %sum82 : f32
          %first20 = arith.cmpi eq, %column80, %zero : index
          %bsel20 = arith.select %first20, %bv, %initial : f32
          %xi84 = arith.addi %x_step, %column84 : index
          %wi84 = arith.addi %w_step, %column84 : index
          %xv84 = memref.load %x[%xi84] : memref<10240xf32>
          %wv84 = memref.load %w[%wi84] : memref<1024000xf32>
          %sum84 = math.fma %xv84, %wv84, %acc21 : f32
          %xi85 = arith.addi %x_step, %column85 : index
          %wi85 = arith.addi %w_step, %column85 : index
          %xv85 = memref.load %x[%xi85] : memref<10240xf32>
          %wv85 = memref.load %w[%wi85] : memref<1024000xf32>
          %sum85 = math.fma %xv85, %wv85, %sum84 : f32
          %xi86 = arith.addi %x_step, %column86 : index
          %wi86 = arith.addi %w_step, %column86 : index
          %xv86 = memref.load %x[%xi86] : memref<10240xf32>
          %wv86 = memref.load %w[%wi86] : memref<1024000xf32>
          %sum86 = math.fma %xv86, %wv86, %sum85 : f32
          %xi87 = arith.addi %x_step, %column87 : index
          %wi87 = arith.addi %w_step, %column87 : index
          %xv87 = memref.load %x[%xi87] : memref<10240xf32>
          %wv87 = memref.load %w[%wi87] : memref<1024000xf32>
          %sum87 = math.fma %xv87, %wv87, %sum86 : f32
          %first21 = arith.cmpi eq, %column84, %zero : index
          %bsel21 = arith.select %first21, %bv, %initial : f32
          %xi88 = arith.addi %x_step, %column88 : index
          %wi88 = arith.addi %w_step, %column88 : index
          %xv88 = memref.load %x[%xi88] : memref<10240xf32>
          %wv88 = memref.load %w[%wi88] : memref<1024000xf32>
          %sum88 = math.fma %xv88, %wv88, %acc22 : f32
          %xi89 = arith.addi %x_step, %column89 : index
          %wi89 = arith.addi %w_step, %column89 : index
          %xv89 = memref.load %x[%xi89] : memref<10240xf32>
          %wv89 = memref.load %w[%wi89] : memref<1024000xf32>
          %sum89 = math.fma %xv89, %wv89, %sum88 : f32
          %xi90 = arith.addi %x_step, %column90 : index
          %wi90 = arith.addi %w_step, %column90 : index
          %xv90 = memref.load %x[%xi90] : memref<10240xf32>
          %wv90 = memref.load %w[%wi90] : memref<1024000xf32>
          %sum90 = math.fma %xv90, %wv90, %sum89 : f32
          %xi91 = arith.addi %x_step, %column91 : index
          %wi91 = arith.addi %w_step, %column91 : index
          %xv91 = memref.load %x[%xi91] : memref<10240xf32>
          %wv91 = memref.load %w[%wi91] : memref<1024000xf32>
          %sum91 = math.fma %xv91, %wv91, %sum90 : f32
          %first22 = arith.cmpi eq, %column88, %zero : index
          %bsel22 = arith.select %first22, %bv, %initial : f32
          %xi92 = arith.addi %x_step, %column92 : index
          %wi92 = arith.addi %w_step, %column92 : index
          %xv92 = memref.load %x[%xi92] : memref<10240xf32>
          %wv92 = memref.load %w[%wi92] : memref<1024000xf32>
          %sum92 = math.fma %xv92, %wv92, %acc23 : f32
          %xi93 = arith.addi %x_step, %column93 : index
          %wi93 = arith.addi %w_step, %column93 : index
          %xv93 = memref.load %x[%xi93] : memref<10240xf32>
          %wv93 = memref.load %w[%wi93] : memref<1024000xf32>
          %sum93 = math.fma %xv93, %wv93, %sum92 : f32
          %xi94 = arith.addi %x_step, %column94 : index
          %wi94 = arith.addi %w_step, %column94 : index
          %xv94 = memref.load %x[%xi94] : memref<10240xf32>
          %wv94 = memref.load %w[%wi94] : memref<1024000xf32>
          %sum94 = math.fma %xv94, %wv94, %sum93 : f32
          %xi95 = arith.addi %x_step, %column95 : index
          %wi95 = arith.addi %w_step, %column95 : index
          %xv95 = memref.load %x[%xi95] : memref<10240xf32>
          %wv95 = memref.load %w[%wi95] : memref<1024000xf32>
          %sum95 = math.fma %xv95, %wv95, %sum94 : f32
          %first23 = arith.cmpi eq, %column92, %zero : index
          %bsel23 = arith.select %first23, %bv, %initial : f32
          %xi96 = arith.addi %x_step, %column96 : index
          %wi96 = arith.addi %w_step, %column96 : index
          %xv96 = memref.load %x[%xi96] : memref<10240xf32>
          %wv96 = memref.load %w[%wi96] : memref<1024000xf32>
          %sum96 = math.fma %xv96, %wv96, %acc24 : f32
          %xi97 = arith.addi %x_step, %column97 : index
          %wi97 = arith.addi %w_step, %column97 : index
          %xv97 = memref.load %x[%xi97] : memref<10240xf32>
          %wv97 = memref.load %w[%wi97] : memref<1024000xf32>
          %sum97 = math.fma %xv97, %wv97, %sum96 : f32
          %xi98 = arith.addi %x_step, %column98 : index
          %wi98 = arith.addi %w_step, %column98 : index
          %xv98 = memref.load %x[%xi98] : memref<10240xf32>
          %wv98 = memref.load %w[%wi98] : memref<1024000xf32>
          %sum98 = math.fma %xv98, %wv98, %sum97 : f32
          %xi99 = arith.addi %x_step, %column99 : index
          %wi99 = arith.addi %w_step, %column99 : index
          %xv99 = memref.load %x[%xi99] : memref<10240xf32>
          %wv99 = memref.load %w[%wi99] : memref<1024000xf32>
          %sum99 = math.fma %xv99, %wv99, %sum98 : f32
          %first24 = arith.cmpi eq, %column96, %zero : index
          %bsel24 = arith.select %first24, %bv, %initial : f32
          %xi100 = arith.addi %x_step, %column100 : index
          %wi100 = arith.addi %w_step, %column100 : index
          %xv100 = memref.load %x[%xi100] : memref<10240xf32>
          %wv100 = memref.load %w[%wi100] : memref<1024000xf32>
          %sum100 = math.fma %xv100, %wv100, %acc25 : f32
          %xi101 = arith.addi %x_step, %column101 : index
          %wi101 = arith.addi %w_step, %column101 : index
          %xv101 = memref.load %x[%xi101] : memref<10240xf32>
          %wv101 = memref.load %w[%wi101] : memref<1024000xf32>
          %sum101 = math.fma %xv101, %wv101, %sum100 : f32
          %xi102 = arith.addi %x_step, %column102 : index
          %wi102 = arith.addi %w_step, %column102 : index
          %xv102 = memref.load %x[%xi102] : memref<10240xf32>
          %wv102 = memref.load %w[%wi102] : memref<1024000xf32>
          %sum102 = math.fma %xv102, %wv102, %sum101 : f32
          %xi103 = arith.addi %x_step, %column103 : index
          %wi103 = arith.addi %w_step, %column103 : index
          %xv103 = memref.load %x[%xi103] : memref<10240xf32>
          %wv103 = memref.load %w[%wi103] : memref<1024000xf32>
          %sum103 = math.fma %xv103, %wv103, %sum102 : f32
          %first25 = arith.cmpi eq, %column100, %zero : index
          %bsel25 = arith.select %first25, %bv, %initial : f32
          %xi104 = arith.addi %x_step, %column104 : index
          %wi104 = arith.addi %w_step, %column104 : index
          %xv104 = memref.load %x[%xi104] : memref<10240xf32>
          %wv104 = memref.load %w[%wi104] : memref<1024000xf32>
          %sum104 = math.fma %xv104, %wv104, %acc26 : f32
          %xi105 = arith.addi %x_step, %column105 : index
          %wi105 = arith.addi %w_step, %column105 : index
          %xv105 = memref.load %x[%xi105] : memref<10240xf32>
          %wv105 = memref.load %w[%wi105] : memref<1024000xf32>
          %sum105 = math.fma %xv105, %wv105, %sum104 : f32
          %xi106 = arith.addi %x_step, %column106 : index
          %wi106 = arith.addi %w_step, %column106 : index
          %xv106 = memref.load %x[%xi106] : memref<10240xf32>
          %wv106 = memref.load %w[%wi106] : memref<1024000xf32>
          %sum106 = math.fma %xv106, %wv106, %sum105 : f32
          %xi107 = arith.addi %x_step, %column107 : index
          %wi107 = arith.addi %w_step, %column107 : index
          %xv107 = memref.load %x[%xi107] : memref<10240xf32>
          %wv107 = memref.load %w[%wi107] : memref<1024000xf32>
          %sum107 = math.fma %xv107, %wv107, %sum106 : f32
          %first26 = arith.cmpi eq, %column104, %zero : index
          %bsel26 = arith.select %first26, %bv, %initial : f32
          %xi108 = arith.addi %x_step, %column108 : index
          %wi108 = arith.addi %w_step, %column108 : index
          %xv108 = memref.load %x[%xi108] : memref<10240xf32>
          %wv108 = memref.load %w[%wi108] : memref<1024000xf32>
          %sum108 = math.fma %xv108, %wv108, %acc27 : f32
          %xi109 = arith.addi %x_step, %column109 : index
          %wi109 = arith.addi %w_step, %column109 : index
          %xv109 = memref.load %x[%xi109] : memref<10240xf32>
          %wv109 = memref.load %w[%wi109] : memref<1024000xf32>
          %sum109 = math.fma %xv109, %wv109, %sum108 : f32
          %xi110 = arith.addi %x_step, %column110 : index
          %wi110 = arith.addi %w_step, %column110 : index
          %xv110 = memref.load %x[%xi110] : memref<10240xf32>
          %wv110 = memref.load %w[%wi110] : memref<1024000xf32>
          %sum110 = math.fma %xv110, %wv110, %sum109 : f32
          %xi111 = arith.addi %x_step, %column111 : index
          %wi111 = arith.addi %w_step, %column111 : index
          %xv111 = memref.load %x[%xi111] : memref<10240xf32>
          %wv111 = memref.load %w[%wi111] : memref<1024000xf32>
          %sum111 = math.fma %xv111, %wv111, %sum110 : f32
          %first27 = arith.cmpi eq, %column108, %zero : index
          %bsel27 = arith.select %first27, %bv, %initial : f32
          %xi112 = arith.addi %x_step, %column112 : index
          %wi112 = arith.addi %w_step, %column112 : index
          %xv112 = memref.load %x[%xi112] : memref<10240xf32>
          %wv112 = memref.load %w[%wi112] : memref<1024000xf32>
          %sum112 = math.fma %xv112, %wv112, %acc28 : f32
          %xi113 = arith.addi %x_step, %column113 : index
          %wi113 = arith.addi %w_step, %column113 : index
          %xv113 = memref.load %x[%xi113] : memref<10240xf32>
          %wv113 = memref.load %w[%wi113] : memref<1024000xf32>
          %sum113 = math.fma %xv113, %wv113, %sum112 : f32
          %xi114 = arith.addi %x_step, %column114 : index
          %wi114 = arith.addi %w_step, %column114 : index
          %xv114 = memref.load %x[%xi114] : memref<10240xf32>
          %wv114 = memref.load %w[%wi114] : memref<1024000xf32>
          %sum114 = math.fma %xv114, %wv114, %sum113 : f32
          %xi115 = arith.addi %x_step, %column115 : index
          %wi115 = arith.addi %w_step, %column115 : index
          %xv115 = memref.load %x[%xi115] : memref<10240xf32>
          %wv115 = memref.load %w[%wi115] : memref<1024000xf32>
          %sum115 = math.fma %xv115, %wv115, %sum114 : f32
          %first28 = arith.cmpi eq, %column112, %zero : index
          %bsel28 = arith.select %first28, %bv, %initial : f32
          %xi116 = arith.addi %x_step, %column116 : index
          %wi116 = arith.addi %w_step, %column116 : index
          %xv116 = memref.load %x[%xi116] : memref<10240xf32>
          %wv116 = memref.load %w[%wi116] : memref<1024000xf32>
          %sum116 = math.fma %xv116, %wv116, %acc29 : f32
          %xi117 = arith.addi %x_step, %column117 : index
          %wi117 = arith.addi %w_step, %column117 : index
          %xv117 = memref.load %x[%xi117] : memref<10240xf32>
          %wv117 = memref.load %w[%wi117] : memref<1024000xf32>
          %sum117 = math.fma %xv117, %wv117, %sum116 : f32
          %xi118 = arith.addi %x_step, %column118 : index
          %wi118 = arith.addi %w_step, %column118 : index
          %xv118 = memref.load %x[%xi118] : memref<10240xf32>
          %wv118 = memref.load %w[%wi118] : memref<1024000xf32>
          %sum118 = math.fma %xv118, %wv118, %sum117 : f32
          %xi119 = arith.addi %x_step, %column119 : index
          %wi119 = arith.addi %w_step, %column119 : index
          %xv119 = memref.load %x[%xi119] : memref<10240xf32>
          %wv119 = memref.load %w[%wi119] : memref<1024000xf32>
          %sum119 = math.fma %xv119, %wv119, %sum118 : f32
          %first29 = arith.cmpi eq, %column116, %zero : index
          %bsel29 = arith.select %first29, %bv, %initial : f32
          %xi120 = arith.addi %x_step, %column120 : index
          %wi120 = arith.addi %w_step, %column120 : index
          %xv120 = memref.load %x[%xi120] : memref<10240xf32>
          %wv120 = memref.load %w[%wi120] : memref<1024000xf32>
          %sum120 = math.fma %xv120, %wv120, %acc30 : f32
          %xi121 = arith.addi %x_step, %column121 : index
          %wi121 = arith.addi %w_step, %column121 : index
          %xv121 = memref.load %x[%xi121] : memref<10240xf32>
          %wv121 = memref.load %w[%wi121] : memref<1024000xf32>
          %sum121 = math.fma %xv121, %wv121, %sum120 : f32
          %xi122 = arith.addi %x_step, %column122 : index
          %wi122 = arith.addi %w_step, %column122 : index
          %xv122 = memref.load %x[%xi122] : memref<10240xf32>
          %wv122 = memref.load %w[%wi122] : memref<1024000xf32>
          %sum122 = math.fma %xv122, %wv122, %sum121 : f32
          %xi123 = arith.addi %x_step, %column123 : index
          %wi123 = arith.addi %w_step, %column123 : index
          %xv123 = memref.load %x[%xi123] : memref<10240xf32>
          %wv123 = memref.load %w[%wi123] : memref<1024000xf32>
          %sum123 = math.fma %xv123, %wv123, %sum122 : f32
          %first30 = arith.cmpi eq, %column120, %zero : index
          %bsel30 = arith.select %first30, %bv, %initial : f32
          %xi124 = arith.addi %x_step, %column124 : index
          %wi124 = arith.addi %w_step, %column124 : index
          %xv124 = memref.load %x[%xi124] : memref<10240xf32>
          %wv124 = memref.load %w[%wi124] : memref<1024000xf32>
          %sum124 = math.fma %xv124, %wv124, %acc31 : f32
          %xi125 = arith.addi %x_step, %column125 : index
          %wi125 = arith.addi %w_step, %column125 : index
          %xv125 = memref.load %x[%xi125] : memref<10240xf32>
          %wv125 = memref.load %w[%wi125] : memref<1024000xf32>
          %sum125 = math.fma %xv125, %wv125, %sum124 : f32
          %xi126 = arith.addi %x_step, %column126 : index
          %wi126 = arith.addi %w_step, %column126 : index
          %xv126 = memref.load %x[%xi126] : memref<10240xf32>
          %wv126 = memref.load %w[%wi126] : memref<1024000xf32>
          %sum126 = math.fma %xv126, %wv126, %sum125 : f32
          %xi127 = arith.addi %x_step, %column127 : index
          %wi127 = arith.addi %w_step, %column127 : index
          %xv127 = memref.load %x[%xi127] : memref<10240xf32>
          %wv127 = memref.load %w[%wi127] : memref<1024000xf32>
          %sum127 = math.fma %xv127, %wv127, %sum126 : f32
          %first31 = arith.cmpi eq, %column124, %zero : index
          %bsel31 = arith.select %first31, %bv, %initial : f32
          scf.yield %sum3, %sum7, %sum11, %sum15, %sum19, %sum23, %sum27, %sum31, %sum35, %sum39, %sum43, %sum47, %sum51, %sum55, %sum59, %sum63, %sum67, %sum71, %sum75, %sum79, %sum83, %sum87, %sum91, %sum95, %sum99, %sum103, %sum107, %sum111, %sum115, %sum119, %sum123, %sum127, %bsel0, %bsel1, %bsel2, %bsel3, %bsel4, %bsel5, %bsel6, %bsel7, %bsel8, %bsel9, %bsel10, %bsel11, %bsel12, %bsel13, %bsel14, %bsel15, %bsel16, %bsel17, %bsel18, %bsel19, %bsel20, %bsel21, %bsel22, %bsel23, %bsel24, %bsel25, %bsel26, %bsel27, %bsel28, %bsel29, %bsel30, %bsel31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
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
