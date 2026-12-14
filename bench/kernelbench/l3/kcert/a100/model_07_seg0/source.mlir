module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s116: memref<1505280xf32>, %s0: memref<9408xf32>, %s1: memref<64xf32>, %s2: memref<4096xf32>, %s3: memref<64xf32>, %s4: memref<110592xf32>, %s5: memref<192xf32>, %s6: memref<12288xf32>, %s7: memref<64xf32>, %s8: memref<18432xf32>, %s9: memref<96xf32>, %s10: memref<110592xf32>, %s11: memref<128xf32>, %s12: memref<3072xf32>, %s13: memref<16xf32>, %s14: memref<12800xf32>, %s15: memref<32xf32>, %s16: memref<6144xf32>, %s17: memref<32xf32>, %s18: memref<32768xf32>, %s19: memref<128xf32>, %s20: memref<32768xf32>, %s21: memref<128xf32>, %s22: memref<221184xf32>, %s23: memref<192xf32>, %s24: memref<8192xf32>, %s25: memref<32xf32>, %s26: memref<76800xf32>, %s27: memref<96xf32>, %s28: memref<16384xf32>, %s29: memref<64xf32>, %s30: memref<92160xf32>, %s31: memref<192xf32>, %s32: memref<46080xf32>, %s33: memref<96xf32>, %s34: memref<179712xf32>, %s35: memref<208xf32>, %s36: memref<7680xf32>, %s37: memref<16xf32>, %s38: memref<19200xf32>, %s39: memref<48xf32>, %s40: memref<30720xf32>, %s41: memref<64xf32>, %s42: memref<81920xf32>, %s43: memref<160xf32>, %s44: memref<57344xf32>, %s45: memref<112xf32>, %s46: memref<225792xf32>, %s47: memref<224xf32>, %s48: memref<12288xf32>, %s49: memref<24xf32>, %s50: memref<38400xf32>, %s51: memref<64xf32>, %s52: memref<32768xf32>, %s53: memref<64xf32>, %s54: memref<65536xf32>, %s55: memref<128xf32>, %s56: memref<65536xf32>, %s57: memref<128xf32>, %s58: memref<294912xf32>, %s59: memref<256xf32>, %s60: memref<12288xf32>, %s61: memref<24xf32>, %s62: memref<38400xf32>, %s63: memref<64xf32>, %s64: memref<32768xf32>, %s65: memref<64xf32>, %s66: memref<57344xf32>, %s67: memref<112xf32>, %s68: memref<73728xf32>, %s69: memref<144xf32>, %s70: memref<373248xf32>, %s71: memref<288xf32>, %s72: memref<16384xf32>, %s73: memref<32xf32>, %s74: memref<51200xf32>, %s75: memref<64xf32>, %s76: memref<32768xf32>, %s77: memref<64xf32>, %s78: memref<135168xf32>, %s79: memref<256xf32>, %s80: memref<84480xf32>, %s81: memref<160xf32>, %s82: memref<460800xf32>, %s83: memref<320xf32>, %s84: memref<16896xf32>, %s85: memref<32xf32>, %s86: memref<102400xf32>, %s87: memref<128xf32>, %s88: memref<67584xf32>, %s89: memref<128xf32>, %s90: memref<212992xf32>, %s91: memref<256xf32>, %s92: memref<133120xf32>, %s93: memref<160xf32>, %s94: memref<460800xf32>, %s95: memref<320xf32>, %s96: memref<26624xf32>, %s97: memref<32xf32>, %s98: memref<102400xf32>, %s99: memref<128xf32>, %s100: memref<106496xf32>, %s101: memref<128xf32>, %s102: memref<319488xf32>, %s103: memref<384xf32>, %s104: memref<159744xf32>, %s105: memref<192xf32>, %s106: memref<663552xf32>, %s107: memref<384xf32>, %s108: memref<39936xf32>, %s109: memref<48xf32>, %s110: memref<153600xf32>, %s111: memref<128xf32>, %s112: memref<106496xf32>, %s113: memref<128xf32>, %s114: memref<1024000xf32>, %s213: memref<10000xf32>, %s115: memref<1000xf32>) {
    %c18439680 = arith.constant 18439680 : index
    %c125440 = arith.constant 125440 : index
    %c64 = arith.constant 64 : index
    %c147 = arith.constant 147 : index
    %c8028160 = arith.constant 8028160 : index
    %c640 = arith.constant 640 : index
    %c40960 = arith.constant 40960 : index
    %c3136 = arith.constant 3136 : index
    %c2007040 = arith.constant 2007040 : index
    %c12288 = arith.constant 12288 : index
    %c501760 = arith.constant 501760 : index
    %c192 = arith.constant 192 : index
    %c7840 = arith.constant 7840 : index
    %c6021120 = arith.constant 6021120 : index
    %c1920 = arith.constant 1920 : index
    %c184320 = arith.constant 184320 : index
    %c960 = arith.constant 960 : index
    %c784 = arith.constant 784 : index
    %c752640 = arith.constant 752640 : index
    %c196608 = arith.constant 196608 : index
    %c3010560 = arith.constant 3010560 : index
    %c2048 = arith.constant 2048 : index
    %c1960 = arith.constant 1960 : index
    %c96 = arith.constant 96 : index
    %c1003520 = arith.constant 1003520 : index
    %c160 = arith.constant 160 : index
    %c163840 = arith.constant 163840 : index
    %c320 = arith.constant 320 : index
    %c250880 = arith.constant 250880 : index
    %c327680 = arith.constant 327680 : index
    %c1280 = arith.constant 1280 : index
    %c256 = arith.constant 256 : index
    %c393216 = arith.constant 393216 : index
    %c4014080 = arith.constant 4014080 : index
    %c3072 = arith.constant 3072 : index
    %c128 = arith.constant 128 : index
    %c1505280 = arith.constant 1505280 : index
    %c2560 = arith.constant 2560 : index
    %c3763200 = arith.constant 3763200 : index
    %c4800 = arith.constant 4800 : index
    %c376320 = arith.constant 376320 : index
    %c188160 = arith.constant 188160 : index
    %c319488 = arith.constant 319488 : index
    %c3328 = arith.constant 3328 : index
    %c490 = arith.constant 490 : index
    %c407680 = arith.constant 407680 : index
    %c952320 = arith.constant 952320 : index
    %c15872 = arith.constant 15872 : index
    %c16 = arith.constant 16 : index
    %c60 = arith.constant 60 : index
    %c51840 = arith.constant 51840 : index
    %c480 = arith.constant 480 : index
    %c94080 = arith.constant 94080 : index
    %c307200 = arith.constant 307200 : index
    %c196 = arith.constant 196 : index
    %c819200 = arith.constant 819200 : index
    %c1600 = arith.constant 1600 : index
    %c512 = arith.constant 512 : index
    %c313600 = arith.constant 313600 : index
    %c1120 = arith.constant 1120 : index
    %c219520 = arith.constant 219520 : index
    %c401408 = arith.constant 401408 : index
    %c878080 = arith.constant 878080 : index
    %c3584 = arith.constant 3584 : index
    %c112 = arith.constant 112 : index
    %c439040 = arith.constant 439040 : index
    %c1015808 = arith.constant 1015808 : index
    %c7936 = arith.constant 7936 : index
    %c24 = arith.constant 24 : index
    %c240 = arith.constant 240 : index
    %c1190400 = arith.constant 1190400 : index
    %c150 = arith.constant 150 : index
    %c5120 = arith.constant 5120 : index
    %c655360 = arith.constant 655360 : index
    %c524288 = arith.constant 524288 : index
    %c4096 = arith.constant 4096 : index
    %c1440 = arith.constant 1440 : index
    %c282240 = arith.constant 282240 : index
    %c663552 = arith.constant 663552 : index
    %c1128960 = arith.constant 1128960 : index
    %c4608 = arith.constant 4608 : index
    %c144 = arith.constant 144 : index
    %c564480 = arith.constant 564480 : index
    %c32 = arith.constant 32 : index
    %c1587200 = arith.constant 1587200 : index
    %c200 = arith.constant 200 : index
    %c1034880 = arith.constant 1034880 : index
    %c1254400 = arith.constant 1254400 : index
    %c627200 = arith.constant 627200 : index
    %c1047552 = arith.constant 1047552 : index
    %c66 = arith.constant 66 : index
    %c103680 = arith.constant 103680 : index
    %c5280 = arith.constant 5280 : index
    %c675840 = arith.constant 675840 : index
    %c528 = arith.constant 528 : index
    %c1630720 = arith.constant 1630720 : index
    %c10 = arith.constant 10 : index
    %c425984 = arith.constant 425984 : index
    %c208 = arith.constant 208 : index
    %c409600 = arith.constant 409600 : index
    %c156800 = arith.constant 156800 : index
    %c104 = arith.constant 104 : index
    %c1024 = arith.constant 1024 : index
    %c384 = arith.constant 384 : index
    %c416 = arith.constant 416 : index
    %c3840 = arith.constant 3840 : index
    %c1179648 = arith.constant 1179648 : index
    %c491520 = arith.constant 491520 : index
    %c6144 = arith.constant 6144 : index
    %c48 = arith.constant 48 : index
    %c614400 = arith.constant 614400 : index
    %c300 = arith.constant 300 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_col_18439680_s0 = memref.alloc() : memref<18439680xf32>
    %ws_conv_part_8028160_s0 = memref.alloc() : memref<8028160xf32>
    %s118 = memref.alloc() : memref<8028160xf32>
    %s119 = memref.alloc() : memref<2007040xf32>
    %ws_conv_wrep_40960_s3 = memref.alloc() : memref<40960xf32>
    %s122 = memref.alloc() : memref<2007040xf32>
    %ws_conv_wgg_u_0_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_1_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_2_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_3_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_4_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_5_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_6_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_7_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_8_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_9_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_10_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_11_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_12_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_13_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_14_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_u_15_12288_s5 = memref.alloc() : memref<12288xf32>
    %ws_conv_wgg_v_0_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_1_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_2_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_3_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_4_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_5_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_6_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_7_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_8_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_9_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_10_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_11_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_12_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_13_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_14_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_v_15_501760_s5 = memref.alloc() : memref<501760xf32>
    %ws_conv_wgg_m_0_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_1_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_2_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_3_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_4_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_5_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_6_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_7_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_8_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_9_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_10_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_11_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_12_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_13_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_14_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %ws_conv_wgg_m_15_1505280_s5 = memref.alloc() : memref<1505280xf32>
    %s124 = memref.alloc() : memref<6021120xf32>
    %s125 = memref.alloc() : memref<1505280xf32>
    %s127 = memref.alloc() : memref<501760xf32>
    %ws_conv_wrep_184320_s9 = memref.alloc() : memref<184320xf32>
    %s128 = memref.alloc() : memref<752640xf32>
    %ws_conv_wgg_u_196608_s10 = memref.alloc() : memref<196608xf32>
    %ws_conv_wgg_v_3010560_s10 = memref.alloc() : memref<3010560xf32>
    %ws_conv_wgg_m_4014080_s10 = memref.alloc() : memref<4014080xf32>
    %s129 = memref.alloc() : memref<1003520xf32>
    %s130 = memref.alloc() : memref<125440xf32>
    %ws_conv_pad_163840_s12 = memref.alloc() : memref<163840xf32>
    %s131 = memref.alloc() : memref<250880xf32>
    %s132 = memref.alloc() : memref<1505280xf32>
    %s134 = memref.alloc() : memref<250880xf32>
    %s135 = memref.alloc() : memref<2007040xf32>
    %ws_conv_wrep_327680_s16 = memref.alloc() : memref<327680xf32>
    %s136 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wrep_327680_s17 = memref.alloc() : memref<327680xf32>
    %s137 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wgg_u_393216_s18 = memref.alloc() : memref<393216xf32>
    %ws_conv_wgg_v_4014080_s18 = memref.alloc() : memref<4014080xf32>
    %ws_conv_wgg_m_6021120_s18 = memref.alloc() : memref<6021120xf32>
    %s138 = memref.alloc() : memref<1505280xf32>
    %s139 = memref.alloc() : memref<250880xf32>
    %ws_conv_pad_327680_s20 = memref.alloc() : memref<327680xf32>
    %s140 = memref.alloc() : memref<752640xf32>
    %s141 = memref.alloc() : memref<2007040xf32>
    %s143 = memref.alloc() : memref<501760xf32>
    %s144 = memref.alloc() : memref<3763200xf32>
    %s145 = memref.alloc() : memref<940800xf32>
    %s147 = memref.alloc() : memref<376320xf32>
    %s148 = memref.alloc() : memref<188160xf32>
    %ws_conv_wgg_u_319488_s27 = memref.alloc() : memref<319488xf32>
    %ws_conv_wgg_v_752640_s27 = memref.alloc() : memref<752640xf32>
    %ws_conv_wgg_m_1630720_s27 = memref.alloc() : memref<1630720xf32>
    %s149 = memref.alloc() : memref<407680xf32>
    %ws_conv_col_952320_s28 = memref.alloc() : memref<952320xf32>
    %ws_conv_part_253952_s28 = memref.alloc() : memref<253952xf32>
    %s150 = memref.alloc() : memref<31360xf32>
    %ws_conv_pad_51840_s29 = memref.alloc() : memref<51840xf32>
    %s151 = memref.alloc() : memref<94080xf32>
    %s152 = memref.alloc() : memref<940800xf32>
    %ws_conv_wrep_307200_s31 = memref.alloc() : memref<307200xf32>
    %s154 = memref.alloc() : memref<125440xf32>
    %s155 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wrep_819200_s33 = memref.alloc() : memref<819200xf32>
    %s156 = memref.alloc() : memref<313600xf32>
    %s157 = memref.alloc() : memref<219520xf32>
    %ws_conv_wgg_u_401408_s35 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_v_878080_s35 = memref.alloc() : memref<878080xf32>
    %ws_conv_wgg_m_1756160_s35 = memref.alloc() : memref<1756160xf32>
    %s158 = memref.alloc() : memref<439040xf32>
    %ws_conv_col_1015808_s36 = memref.alloc() : memref<1015808xf32>
    %ws_conv_part_190464_s36 = memref.alloc() : memref<190464xf32>
    %s159 = memref.alloc() : memref<47040xf32>
    %ws_conv_col_1190400_s37 = memref.alloc() : memref<1190400xf32>
    %ws_conv_part_507904_s37 = memref.alloc() : memref<507904xf32>
    %s160 = memref.alloc() : memref<125440xf32>
    %s161 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wrep_327680_s39 = memref.alloc() : memref<327680xf32>
    %s163 = memref.alloc() : memref<125440xf32>
    %s164 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wrep_655360_s41 = memref.alloc() : memref<655360xf32>
    %s165 = memref.alloc() : memref<250880xf32>
    %ws_conv_wrep_655360_s42 = memref.alloc() : memref<655360xf32>
    %s166 = memref.alloc() : memref<250880xf32>
    %ws_conv_wgg_u_524288_s43 = memref.alloc() : memref<524288xf32>
    %ws_conv_wgg_v_1003520_s43 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wgg_m_2007040_s43 = memref.alloc() : memref<2007040xf32>
    %s167 = memref.alloc() : memref<501760xf32>
    %ws_conv_col_1015808_s44 = memref.alloc() : memref<1015808xf32>
    %ws_conv_part_190464_s44 = memref.alloc() : memref<190464xf32>
    %s168 = memref.alloc() : memref<47040xf32>
    %ws_conv_col_1190400_s45 = memref.alloc() : memref<1190400xf32>
    %ws_conv_part_507904_s45 = memref.alloc() : memref<507904xf32>
    %s169 = memref.alloc() : memref<125440xf32>
    %s170 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wrep_327680_s47 = memref.alloc() : memref<327680xf32>
    %s172 = memref.alloc() : memref<125440xf32>
    %s173 = memref.alloc() : memref<1003520xf32>
    %s174 = memref.alloc() : memref<219520xf32>
    %s175 = memref.alloc() : memref<282240xf32>
    %ws_conv_wgg_u_663552_s51 = memref.alloc() : memref<663552xf32>
    %ws_conv_wgg_v_1128960_s51 = memref.alloc() : memref<1128960xf32>
    %ws_conv_wgg_m_2257920_s51 = memref.alloc() : memref<2257920xf32>
    %s176 = memref.alloc() : memref<564480xf32>
    %ws_conv_col_1015808_s52 = memref.alloc() : memref<1015808xf32>
    %ws_conv_part_507904_s52 = memref.alloc() : memref<507904xf32>
    %s177 = memref.alloc() : memref<62720xf32>
    %ws_conv_col_1587200_s53 = memref.alloc() : memref<1587200xf32>
    %ws_conv_part_507904_s53 = memref.alloc() : memref<507904xf32>
    %s178 = memref.alloc() : memref<125440xf32>
    %s179 = memref.alloc() : memref<1003520xf32>
    %ws_conv_wrep_327680_s55 = memref.alloc() : memref<327680xf32>
    %s181 = memref.alloc() : memref<125440xf32>
    %s182 = memref.alloc() : memref<1034880xf32>
    %s183 = memref.alloc() : memref<501760xf32>
    %s184 = memref.alloc() : memref<313600xf32>
    %ws_conv_wgg_u_819200_s59 = memref.alloc() : memref<819200xf32>
    %ws_conv_wgg_v_1254400_s59 = memref.alloc() : memref<1254400xf32>
    %ws_conv_wgg_m_2508800_s59 = memref.alloc() : memref<2508800xf32>
    %s185 = memref.alloc() : memref<627200xf32>
    %ws_conv_col_1047552_s60 = memref.alloc() : memref<1047552xf32>
    %ws_conv_part_507904_s60 = memref.alloc() : memref<507904xf32>
    %s186 = memref.alloc() : memref<62720xf32>
    %ws_conv_pad_103680_s61 = memref.alloc() : memref<103680xf32>
    %s187 = memref.alloc() : memref<250880xf32>
    %s188 = memref.alloc() : memref<1034880xf32>
    %ws_conv_wrep_675840_s63 = memref.alloc() : memref<675840xf32>
    %s190 = memref.alloc() : memref<250880xf32>
    %s191 = memref.alloc() : memref<1630720xf32>
    %s192 = memref.alloc() : memref<407680xf32>
    %ws_conv_col_425984_s66 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_524288_s66 = memref.alloc() : memref<524288xf32>
    %s194 = memref.alloc() : memref<125440xf32>
    %ws_conv_col_425984_s67 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_327680_s67 = memref.alloc() : memref<327680xf32>
    %s195 = memref.alloc() : memref<78400xf32>
    %ws_conv_wgg_u_819200_s68 = memref.alloc() : memref<819200xf32>
    %ws_conv_wgg_v_409600_s68 = memref.alloc() : memref<409600xf32>
    %ws_conv_wgg_m_819200_s68 = memref.alloc() : memref<819200xf32>
    %s196 = memref.alloc() : memref<156800xf32>
    %ws_conv_col_425984_s69 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_131072_s69 = memref.alloc() : memref<131072xf32>
    %s197 = memref.alloc() : memref<15680xf32>
    %ws_conv_col_409600_s70 = memref.alloc() : memref<409600xf32>
    %ws_conv_part_262144_s70 = memref.alloc() : memref<262144xf32>
    %s198 = memref.alloc() : memref<62720xf32>
    %s199 = memref.alloc() : memref<407680xf32>
    %ws_conv_col_425984_s72 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_262144_s72 = memref.alloc() : memref<262144xf32>
    %s201 = memref.alloc() : memref<62720xf32>
    %s202 = memref.alloc() : memref<407680xf32>
    %ws_conv_col_425984_s74 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_393216_s74 = memref.alloc() : memref<393216xf32>
    %s203 = memref.alloc() : memref<188160xf32>
    %ws_conv_col_425984_s75 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_393216_s75 = memref.alloc() : memref<393216xf32>
    %s204 = memref.alloc() : memref<94080xf32>
    %ws_conv_wgg_u_1179648_s76 = memref.alloc() : memref<1179648xf32>
    %ws_conv_wgg_v_491520_s76 = memref.alloc() : memref<491520xf32>
    %ws_conv_wgg_m_983040_s76 = memref.alloc() : memref<983040xf32>
    %s205 = memref.alloc() : memref<188160xf32>
    %ws_conv_col_425984_s77 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_196608_s77 = memref.alloc() : memref<196608xf32>
    %s206 = memref.alloc() : memref<23520xf32>
    %ws_conv_col_614400_s78 = memref.alloc() : memref<614400xf32>
    %ws_conv_part_262144_s78 = memref.alloc() : memref<262144xf32>
    %s207 = memref.alloc() : memref<62720xf32>
    %s208 = memref.alloc() : memref<407680xf32>
    %ws_conv_col_425984_s80 = memref.alloc() : memref<425984xf32>
    %ws_conv_part_262144_s80 = memref.alloc() : memref<262144xf32>
    %s210 = memref.alloc() : memref<62720xf32>
    %s211 = memref.alloc() : memref<501760xf32>
    %s212 = memref.alloc() : memref<10240xf32>
    func.call @conv_im2col(%s116, %ws_conv_col_18439680_s0, %c18439680) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<1505280xf32>, memref<18439680xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_18439680_s0, %s0, %ws_conv_part_8028160_s0, %c125440, %c64, %c147) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<18439680xf32>, memref<9408xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_8028160_s0, %s118, %s1, %c8028160) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<8028160xf32>, memref<8028160xf32>, memref<64xf32>, index) -> ()
    func.call @pool(%s118, %s119, %c640) {kcert.stage = "s2_archived_pool"} : (memref<8028160xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_weight_replicate(%s2, %ws_conv_wrep_40960_s3, %c40960) {kcert.stage = "s3_archived_conv_grouped_gemm_0"} : (memref<4096xf32>, memref<40960xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_40960_s3, %s119, %s122, %c640, %c3136, %c64) {kcert.stage = "s3_archived_conv_grouped_gemm_1"} : (memref<40960xf32>, memref<2007040xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @conv_epilogue(%s122, %s3, %c2007040) {kcert.stage = "s3_archived_conv_grouped_gemm_2"} : (memref<2007040xf32>, memref<64xf32>, index) -> ()
    func.call @conv_wgg_weight(%s4, %ws_conv_wgg_u_0_12288_s5, %ws_conv_wgg_u_1_12288_s5, %ws_conv_wgg_u_2_12288_s5, %ws_conv_wgg_u_3_12288_s5, %ws_conv_wgg_u_4_12288_s5, %ws_conv_wgg_u_5_12288_s5, %ws_conv_wgg_u_6_12288_s5, %ws_conv_wgg_u_7_12288_s5, %ws_conv_wgg_u_8_12288_s5, %ws_conv_wgg_u_9_12288_s5, %ws_conv_wgg_u_10_12288_s5, %ws_conv_wgg_u_11_12288_s5, %ws_conv_wgg_u_12_12288_s5, %ws_conv_wgg_u_13_12288_s5, %ws_conv_wgg_u_14_12288_s5, %ws_conv_wgg_u_15_12288_s5, %c12288) {kcert.stage = "s5_archived_conv_winograd_gemm_0"} : (memref<110592xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, memref<12288xf32>, index) -> ()
    func.call @conv_wgg_input(%s122, %ws_conv_wgg_v_0_501760_s5, %ws_conv_wgg_v_1_501760_s5, %ws_conv_wgg_v_2_501760_s5, %ws_conv_wgg_v_3_501760_s5, %ws_conv_wgg_v_4_501760_s5, %ws_conv_wgg_v_5_501760_s5, %ws_conv_wgg_v_6_501760_s5, %ws_conv_wgg_v_7_501760_s5, %ws_conv_wgg_v_8_501760_s5, %ws_conv_wgg_v_9_501760_s5, %ws_conv_wgg_v_10_501760_s5, %ws_conv_wgg_v_11_501760_s5, %ws_conv_wgg_v_12_501760_s5, %ws_conv_wgg_v_13_501760_s5, %ws_conv_wgg_v_14_501760_s5, %ws_conv_wgg_v_15_501760_s5, %c501760) {kcert.stage = "s5_archived_conv_winograd_gemm_1"} : (memref<2007040xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_0_12288_s5, %ws_conv_wgg_v_0_501760_s5, %ws_conv_wgg_m_0_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_2"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_1_12288_s5, %ws_conv_wgg_v_1_501760_s5, %ws_conv_wgg_m_1_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_3"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_2_12288_s5, %ws_conv_wgg_v_2_501760_s5, %ws_conv_wgg_m_2_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_4"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_3_12288_s5, %ws_conv_wgg_v_3_501760_s5, %ws_conv_wgg_m_3_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_5"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_4_12288_s5, %ws_conv_wgg_v_4_501760_s5, %ws_conv_wgg_m_4_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_6"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_5_12288_s5, %ws_conv_wgg_v_5_501760_s5, %ws_conv_wgg_m_5_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_7"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_6_12288_s5, %ws_conv_wgg_v_6_501760_s5, %ws_conv_wgg_m_6_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_8"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_7_12288_s5, %ws_conv_wgg_v_7_501760_s5, %ws_conv_wgg_m_7_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_9"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_8_12288_s5, %ws_conv_wgg_v_8_501760_s5, %ws_conv_wgg_m_8_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_10"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_9_12288_s5, %ws_conv_wgg_v_9_501760_s5, %ws_conv_wgg_m_9_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_11"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_10_12288_s5, %ws_conv_wgg_v_10_501760_s5, %ws_conv_wgg_m_10_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_12"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_11_12288_s5, %ws_conv_wgg_v_11_501760_s5, %ws_conv_wgg_m_11_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_13"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_12_12288_s5, %ws_conv_wgg_v_12_501760_s5, %ws_conv_wgg_m_12_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_14"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_13_12288_s5, %ws_conv_wgg_v_13_501760_s5, %ws_conv_wgg_m_13_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_15"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_14_12288_s5, %ws_conv_wgg_v_14_501760_s5, %ws_conv_wgg_m_14_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_16"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_15_12288_s5, %ws_conv_wgg_v_15_501760_s5, %ws_conv_wgg_m_15_1505280_s5, %c192, %c7840, %c64) {kcert.stage = "s5_archived_conv_winograd_gemm_17"} : (memref<12288xf32>, memref<501760xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_0_1505280_s5, %ws_conv_wgg_m_1_1505280_s5, %ws_conv_wgg_m_2_1505280_s5, %ws_conv_wgg_m_3_1505280_s5, %ws_conv_wgg_m_4_1505280_s5, %ws_conv_wgg_m_5_1505280_s5, %ws_conv_wgg_m_6_1505280_s5, %ws_conv_wgg_m_7_1505280_s5, %ws_conv_wgg_m_8_1505280_s5, %ws_conv_wgg_m_9_1505280_s5, %ws_conv_wgg_m_10_1505280_s5, %ws_conv_wgg_m_11_1505280_s5, %ws_conv_wgg_m_12_1505280_s5, %ws_conv_wgg_m_13_1505280_s5, %ws_conv_wgg_m_14_1505280_s5, %ws_conv_wgg_m_15_1505280_s5, %s124, %s5, %c6021120) {kcert.stage = "s5_archived_conv_winograd_gemm_18"} : (memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, memref<6021120xf32>, memref<192xf32>, index) -> ()
    func.call @pool_0(%s124, %s125, %c1920) {kcert.stage = "s7_archived_pool"} : (memref<6021120xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d(%s125, %s6, %s127, %c640) {kcert.stage = "s8_archived_conv_direct_0"} : (memref<1505280xf32>, memref<12288xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_epilogue_0(%s127, %s7, %c501760) {kcert.stage = "s8_archived_conv_direct_1"} : (memref<501760xf32>, memref<64xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s8, %ws_conv_wrep_184320_s9, %c184320) {kcert.stage = "s9_archived_conv_grouped_gemm_0"} : (memref<18432xf32>, memref<184320xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_184320_s9, %s125, %s128, %c960, %c784, %c192) {kcert.stage = "s9_archived_conv_grouped_gemm_1"} : (memref<184320xf32>, memref<1505280xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @conv_epilogue_1(%s128, %s9, %c752640) {kcert.stage = "s9_archived_conv_grouped_gemm_2"} : (memref<752640xf32>, memref<96xf32>, index) -> ()
    func.call @conv_wgg_weight_0(%s10, %ws_conv_wgg_u_196608_s10, %c196608) {kcert.stage = "s10_archived_conv_winograd_gemm_0"} : (memref<110592xf32>, memref<196608xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s128, %ws_conv_wgg_v_3010560_s10, %c3010560) {kcert.stage = "s10_archived_conv_winograd_gemm_1"} : (memref<752640xf32>, memref<3010560xf32>, index) -> ()
    func.call @conv_wgg_gemm(%ws_conv_wgg_u_196608_s10, %ws_conv_wgg_v_3010560_s10, %ws_conv_wgg_m_4014080_s10, %c2048, %c1960, %c96) {kcert.stage = "s10_archived_conv_winograd_gemm_2"} : (memref<196608xf32>, memref<3010560xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_4014080_s10, %s129, %s11, %c1003520) {kcert.stage = "s10_archived_conv_winograd_gemm_3"} : (memref<4014080xf32>, memref<1003520xf32>, memref<128xf32>, index) -> ()
    func.call @conv2d_0(%s125, %s12, %s130, %c160) {kcert.stage = "s11_archived_conv_direct_0"} : (memref<1505280xf32>, memref<3072xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_epilogue_2(%s130, %s13, %c125440) {kcert.stage = "s11_archived_conv_direct_1"} : (memref<125440xf32>, memref<16xf32>, index) -> ()
    func.call @conv_pad(%s130, %ws_conv_pad_163840_s12, %c163840) {kcert.stage = "s12_archived_conv_direct_0"} : (memref<125440xf32>, memref<163840xf32>, index) -> ()
    func.call @conv2d_1(%ws_conv_pad_163840_s12, %s14, %s131, %c320) {kcert.stage = "s12_archived_conv_direct_1"} : (memref<163840xf32>, memref<12800xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_epilogue_3(%s131, %s15, %c250880) {kcert.stage = "s12_archived_conv_direct_2"} : (memref<250880xf32>, memref<32xf32>, index) -> ()
    func.call @pool_1(%s125, %s132, %c1920) {kcert.stage = "s13_archived_pool"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d_2(%s132, %s16, %s134, %c320) {kcert.stage = "s14_archived_conv_direct_0"} : (memref<1505280xf32>, memref<6144xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_epilogue_3(%s134, %s17, %c250880) {kcert.stage = "s14_archived_conv_direct_1"} : (memref<250880xf32>, memref<32xf32>, index) -> ()
    func.call @cat(%s127, %s129, %s131, %s134, %s135, %c2007040) {kcert.stage = "s15_archived_cat"} : (memref<501760xf32>, memref<1003520xf32>, memref<250880xf32>, memref<250880xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s18, %ws_conv_wrep_327680_s16, %c327680) {kcert.stage = "s16_archived_conv_grouped_gemm_0"} : (memref<32768xf32>, memref<327680xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_327680_s16, %s135, %s136, %c1280, %c784, %c256) {kcert.stage = "s16_archived_conv_grouped_gemm_1"} : (memref<327680xf32>, memref<2007040xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_epilogue_4(%s136, %s19, %c1003520) {kcert.stage = "s16_archived_conv_grouped_gemm_2"} : (memref<1003520xf32>, memref<128xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s20, %ws_conv_wrep_327680_s17, %c327680) {kcert.stage = "s17_archived_conv_grouped_gemm_0"} : (memref<32768xf32>, memref<327680xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_327680_s17, %s135, %s137, %c1280, %c784, %c256) {kcert.stage = "s17_archived_conv_grouped_gemm_1"} : (memref<327680xf32>, memref<2007040xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_epilogue_4(%s137, %s21, %c1003520) {kcert.stage = "s17_archived_conv_grouped_gemm_2"} : (memref<1003520xf32>, memref<128xf32>, index) -> ()
    func.call @conv_wgg_weight_1(%s22, %ws_conv_wgg_u_393216_s18, %c393216) {kcert.stage = "s18_archived_conv_winograd_gemm_0"} : (memref<221184xf32>, memref<393216xf32>, index) -> ()
    func.call @conv_wgg_input_1(%s137, %ws_conv_wgg_v_4014080_s18, %c4014080) {kcert.stage = "s18_archived_conv_winograd_gemm_1"} : (memref<1003520xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_wgg_gemm_0(%ws_conv_wgg_u_393216_s18, %ws_conv_wgg_v_4014080_s18, %ws_conv_wgg_m_6021120_s18, %c3072, %c1960, %c128) {kcert.stage = "s18_archived_conv_winograd_gemm_2"} : (memref<393216xf32>, memref<4014080xf32>, memref<6021120xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_1(%ws_conv_wgg_m_6021120_s18, %s138, %s23, %c1505280) {kcert.stage = "s18_archived_conv_winograd_gemm_3"} : (memref<6021120xf32>, memref<1505280xf32>, memref<192xf32>, index) -> ()
    func.call @conv2d_3(%s135, %s24, %s139, %c320) {kcert.stage = "s19_archived_conv_direct_0"} : (memref<2007040xf32>, memref<8192xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_epilogue_3(%s139, %s25, %c250880) {kcert.stage = "s19_archived_conv_direct_1"} : (memref<250880xf32>, memref<32xf32>, index) -> ()
    func.call @conv_pad_0(%s139, %ws_conv_pad_327680_s20, %c327680) {kcert.stage = "s20_archived_conv_direct_0"} : (memref<250880xf32>, memref<327680xf32>, index) -> ()
    func.call @conv2d_4(%ws_conv_pad_327680_s20, %s26, %s140, %c960) {kcert.stage = "s20_archived_conv_direct_1"} : (memref<327680xf32>, memref<76800xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_epilogue_1(%s140, %s27, %c752640) {kcert.stage = "s20_archived_conv_direct_2"} : (memref<752640xf32>, memref<96xf32>, index) -> ()
    func.call @pool_2(%s135, %s141, %c2560) {kcert.stage = "s21_archived_pool"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_5(%s141, %s28, %s143, %c640) {kcert.stage = "s22_archived_conv_direct_0"} : (memref<2007040xf32>, memref<16384xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_epilogue_0(%s143, %s29, %c501760) {kcert.stage = "s22_archived_conv_direct_1"} : (memref<501760xf32>, memref<64xf32>, index) -> ()
    func.call @cat_0(%s136, %s138, %s140, %s143, %s144, %c3763200) {kcert.stage = "s23_archived_cat"} : (memref<1003520xf32>, memref<1505280xf32>, memref<752640xf32>, memref<501760xf32>, memref<3763200xf32>, index) -> ()
    func.call @pool_3(%s144, %s145, %c4800) {kcert.stage = "s24_archived_pool"} : (memref<3763200xf32>, memref<940800xf32>, index) -> ()
    func.call @conv2d_6(%s145, %s30, %s147, %c1920) {kcert.stage = "s25_archived_conv_direct_0"} : (memref<940800xf32>, memref<92160xf32>, memref<376320xf32>, index) -> ()
    func.call @conv_epilogue_5(%s147, %s31, %c376320) {kcert.stage = "s25_archived_conv_direct_1"} : (memref<376320xf32>, memref<192xf32>, index) -> ()
    func.call @conv2d_7(%s145, %s32, %s148, %c960) {kcert.stage = "s26_archived_conv_direct_0"} : (memref<940800xf32>, memref<46080xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_epilogue_6(%s148, %s33, %c188160) {kcert.stage = "s26_archived_conv_direct_1"} : (memref<188160xf32>, memref<96xf32>, index) -> ()
    func.call @conv_wgg_weight_2(%s34, %ws_conv_wgg_u_319488_s27, %c319488) {kcert.stage = "s27_archived_conv_winograd_gemm_0"} : (memref<179712xf32>, memref<319488xf32>, index) -> ()
    func.call @conv_wgg_input_2(%s148, %ws_conv_wgg_v_752640_s27, %c752640) {kcert.stage = "s27_archived_conv_winograd_gemm_1"} : (memref<188160xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_wgg_gemm_1(%ws_conv_wgg_u_319488_s27, %ws_conv_wgg_v_752640_s27, %ws_conv_wgg_m_1630720_s27, %c3328, %c490, %c96) {kcert.stage = "s27_archived_conv_winograd_gemm_2"} : (memref<319488xf32>, memref<752640xf32>, memref<1630720xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_2(%ws_conv_wgg_m_1630720_s27, %s149, %s35, %c407680) {kcert.stage = "s27_archived_conv_winograd_gemm_3"} : (memref<1630720xf32>, memref<407680xf32>, memref<208xf32>, index) -> ()
    func.call @conv_im2col_0(%s145, %ws_conv_col_952320_s28, %c952320) {kcert.stage = "s28_archived_conv_gemm_0"} : (memref<940800xf32>, memref<952320xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_952320_s28, %s36, %ws_conv_part_253952_s28, %c15872, %c16, %c60) {kcert.stage = "s28_archived_conv_gemm_1"} : (memref<952320xf32>, memref<7680xf32>, memref<253952xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_253952_s28, %s150, %s37, %c160) {kcert.stage = "s28_archived_conv_gemm_2"} : (memref<253952xf32>, memref<31360xf32>, memref<16xf32>, index) -> ()
    func.call @conv_pad_1(%s150, %ws_conv_pad_51840_s29, %c51840) {kcert.stage = "s29_archived_conv_direct_0"} : (memref<31360xf32>, memref<51840xf32>, index) -> ()
    func.call @conv2d_8(%ws_conv_pad_51840_s29, %s38, %s151, %c480) {kcert.stage = "s29_archived_conv_direct_1"} : (memref<51840xf32>, memref<19200xf32>, memref<94080xf32>, index) -> ()
    func.call @conv_epilogue_7(%s151, %s39, %c94080) {kcert.stage = "s29_archived_conv_direct_2"} : (memref<94080xf32>, memref<48xf32>, index) -> ()
    func.call @pool_4(%s145, %s152, %c4800) {kcert.stage = "s30_archived_pool"} : (memref<940800xf32>, memref<940800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s40, %ws_conv_wrep_307200_s31, %c307200) {kcert.stage = "s31_archived_conv_grouped_gemm_0"} : (memref<30720xf32>, memref<307200xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_307200_s31, %s152, %s154, %c640, %c196, %c480) {kcert.stage = "s31_archived_conv_grouped_gemm_1"} : (memref<307200xf32>, memref<940800xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @conv_epilogue_8(%s154, %s41, %c125440) {kcert.stage = "s31_archived_conv_grouped_gemm_2"} : (memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @cat_1(%s147, %s149, %s151, %s154, %s155, %c1003520) {kcert.stage = "s32_archived_cat"} : (memref<376320xf32>, memref<407680xf32>, memref<94080xf32>, memref<125440xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_weight_replicate_3(%s42, %ws_conv_wrep_819200_s33, %c819200) {kcert.stage = "s33_archived_conv_grouped_gemm_0"} : (memref<81920xf32>, memref<819200xf32>, index) -> ()
    func.call @conv_grouped_gemm_3(%ws_conv_wrep_819200_s33, %s155, %s156, %c1600, %c196, %c512) {kcert.stage = "s33_archived_conv_grouped_gemm_1"} : (memref<819200xf32>, memref<1003520xf32>, memref<313600xf32>, index, index, index) -> ()
    func.call @conv_epilogue_9(%s156, %s43, %c313600) {kcert.stage = "s33_archived_conv_grouped_gemm_2"} : (memref<313600xf32>, memref<160xf32>, index) -> ()
    func.call @conv2d_9(%s155, %s44, %s157, %c1120) {kcert.stage = "s34_archived_conv_direct_0"} : (memref<1003520xf32>, memref<57344xf32>, memref<219520xf32>, index) -> ()
    func.call @conv_epilogue_10(%s157, %s45, %c219520) {kcert.stage = "s34_archived_conv_direct_1"} : (memref<219520xf32>, memref<112xf32>, index) -> ()
    func.call @conv_wgg_weight_3(%s46, %ws_conv_wgg_u_401408_s35, %c401408) {kcert.stage = "s35_archived_conv_winograd_gemm_0"} : (memref<225792xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_input_3(%s157, %ws_conv_wgg_v_878080_s35, %c878080) {kcert.stage = "s35_archived_conv_winograd_gemm_1"} : (memref<219520xf32>, memref<878080xf32>, index) -> ()
    func.call @conv_wgg_gemm_2(%ws_conv_wgg_u_401408_s35, %ws_conv_wgg_v_878080_s35, %ws_conv_wgg_m_1756160_s35, %c3584, %c490, %c112) {kcert.stage = "s35_archived_conv_winograd_gemm_2"} : (memref<401408xf32>, memref<878080xf32>, memref<1756160xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_3(%ws_conv_wgg_m_1756160_s35, %s158, %s47, %c439040) {kcert.stage = "s35_archived_conv_winograd_gemm_3"} : (memref<1756160xf32>, memref<439040xf32>, memref<224xf32>, index) -> ()
    func.call @conv_im2col_1(%s155, %ws_conv_col_1015808_s36, %c1015808) {kcert.stage = "s36_archived_conv_gemm_0"} : (memref<1003520xf32>, memref<1015808xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_1015808_s36, %s48, %ws_conv_part_190464_s36, %c7936, %c24, %c128) {kcert.stage = "s36_archived_conv_gemm_1"} : (memref<1015808xf32>, memref<12288xf32>, memref<190464xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_190464_s36, %s159, %s49, %c240) {kcert.stage = "s36_archived_conv_gemm_2"} : (memref<190464xf32>, memref<47040xf32>, memref<24xf32>, index) -> ()
    func.call @conv_im2col_2(%s159, %ws_conv_col_1190400_s37, %c1190400) {kcert.stage = "s37_archived_conv_gemm_0"} : (memref<47040xf32>, memref<1190400xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_col_1190400_s37, %s50, %ws_conv_part_507904_s37, %c7936, %c64, %c150) {kcert.stage = "s37_archived_conv_gemm_1"} : (memref<1190400xf32>, memref<38400xf32>, memref<507904xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_507904_s37, %s160, %s51, %c640) {kcert.stage = "s37_archived_conv_gemm_2"} : (memref<507904xf32>, memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @pool_5(%s155, %s161, %c5120) {kcert.stage = "s38_archived_pool"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s52, %ws_conv_wrep_327680_s39, %c327680) {kcert.stage = "s39_archived_conv_grouped_gemm_0"} : (memref<32768xf32>, memref<327680xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_327680_s39, %s161, %s163, %c640, %c196, %c512) {kcert.stage = "s39_archived_conv_grouped_gemm_1"} : (memref<327680xf32>, memref<1003520xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @conv_epilogue_8(%s163, %s53, %c125440) {kcert.stage = "s39_archived_conv_grouped_gemm_2"} : (memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @cat_2(%s156, %s158, %s160, %s163, %s164, %c1003520) {kcert.stage = "s40_archived_cat"} : (memref<313600xf32>, memref<439040xf32>, memref<125440xf32>, memref<125440xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s54, %ws_conv_wrep_655360_s41, %c655360) {kcert.stage = "s41_archived_conv_grouped_gemm_0"} : (memref<65536xf32>, memref<655360xf32>, index) -> ()
    func.call @conv_grouped_gemm_5(%ws_conv_wrep_655360_s41, %s164, %s165, %c1280, %c196, %c512) {kcert.stage = "s41_archived_conv_grouped_gemm_1"} : (memref<655360xf32>, memref<1003520xf32>, memref<250880xf32>, index, index, index) -> ()
    func.call @conv_epilogue_11(%s165, %s55, %c250880) {kcert.stage = "s41_archived_conv_grouped_gemm_2"} : (memref<250880xf32>, memref<128xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s56, %ws_conv_wrep_655360_s42, %c655360) {kcert.stage = "s42_archived_conv_grouped_gemm_0"} : (memref<65536xf32>, memref<655360xf32>, index) -> ()
    func.call @conv_grouped_gemm_5(%ws_conv_wrep_655360_s42, %s164, %s166, %c1280, %c196, %c512) {kcert.stage = "s42_archived_conv_grouped_gemm_1"} : (memref<655360xf32>, memref<1003520xf32>, memref<250880xf32>, index, index, index) -> ()
    func.call @conv_epilogue_11(%s166, %s57, %c250880) {kcert.stage = "s42_archived_conv_grouped_gemm_2"} : (memref<250880xf32>, memref<128xf32>, index) -> ()
    func.call @conv_wgg_weight_4(%s58, %ws_conv_wgg_u_524288_s43, %c524288) {kcert.stage = "s43_archived_conv_winograd_gemm_0"} : (memref<294912xf32>, memref<524288xf32>, index) -> ()
    func.call @conv_wgg_input_4(%s166, %ws_conv_wgg_v_1003520_s43, %c1003520) {kcert.stage = "s43_archived_conv_winograd_gemm_1"} : (memref<250880xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_wgg_gemm_3(%ws_conv_wgg_u_524288_s43, %ws_conv_wgg_v_1003520_s43, %ws_conv_wgg_m_2007040_s43, %c4096, %c490, %c128) {kcert.stage = "s43_archived_conv_winograd_gemm_2"} : (memref<524288xf32>, memref<1003520xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_4(%ws_conv_wgg_m_2007040_s43, %s167, %s59, %c501760) {kcert.stage = "s43_archived_conv_winograd_gemm_3"} : (memref<2007040xf32>, memref<501760xf32>, memref<256xf32>, index) -> ()
    func.call @conv_im2col_1(%s164, %ws_conv_col_1015808_s44, %c1015808) {kcert.stage = "s44_archived_conv_gemm_0"} : (memref<1003520xf32>, memref<1015808xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_1015808_s44, %s60, %ws_conv_part_190464_s44, %c7936, %c24, %c128) {kcert.stage = "s44_archived_conv_gemm_1"} : (memref<1015808xf32>, memref<12288xf32>, memref<190464xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_190464_s44, %s168, %s61, %c240) {kcert.stage = "s44_archived_conv_gemm_2"} : (memref<190464xf32>, memref<47040xf32>, memref<24xf32>, index) -> ()
    func.call @conv_im2col_2(%s168, %ws_conv_col_1190400_s45, %c1190400) {kcert.stage = "s45_archived_conv_gemm_0"} : (memref<47040xf32>, memref<1190400xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_col_1190400_s45, %s62, %ws_conv_part_507904_s45, %c7936, %c64, %c150) {kcert.stage = "s45_archived_conv_gemm_1"} : (memref<1190400xf32>, memref<38400xf32>, memref<507904xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_507904_s45, %s169, %s63, %c640) {kcert.stage = "s45_archived_conv_gemm_2"} : (memref<507904xf32>, memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @pool_5(%s164, %s170, %c5120) {kcert.stage = "s46_archived_pool"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s64, %ws_conv_wrep_327680_s47, %c327680) {kcert.stage = "s47_archived_conv_grouped_gemm_0"} : (memref<32768xf32>, memref<327680xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_327680_s47, %s170, %s172, %c640, %c196, %c512) {kcert.stage = "s47_archived_conv_grouped_gemm_1"} : (memref<327680xf32>, memref<1003520xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @conv_epilogue_8(%s172, %s65, %c125440) {kcert.stage = "s47_archived_conv_grouped_gemm_2"} : (memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @cat_3(%s165, %s167, %s169, %s172, %s173, %c1003520) {kcert.stage = "s48_archived_cat"} : (memref<250880xf32>, memref<501760xf32>, memref<125440xf32>, memref<125440xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_9(%s173, %s66, %s174, %c1120) {kcert.stage = "s49_archived_conv_direct_0"} : (memref<1003520xf32>, memref<57344xf32>, memref<219520xf32>, index) -> ()
    func.call @conv_epilogue_10(%s174, %s67, %c219520) {kcert.stage = "s49_archived_conv_direct_1"} : (memref<219520xf32>, memref<112xf32>, index) -> ()
    func.call @conv2d_10(%s173, %s68, %s175, %c1440) {kcert.stage = "s50_archived_conv_direct_0"} : (memref<1003520xf32>, memref<73728xf32>, memref<282240xf32>, index) -> ()
    func.call @conv_epilogue_12(%s175, %s69, %c282240) {kcert.stage = "s50_archived_conv_direct_1"} : (memref<282240xf32>, memref<144xf32>, index) -> ()
    func.call @conv_wgg_weight_5(%s70, %ws_conv_wgg_u_663552_s51, %c663552) {kcert.stage = "s51_archived_conv_winograd_gemm_0"} : (memref<373248xf32>, memref<663552xf32>, index) -> ()
    func.call @conv_wgg_input_5(%s175, %ws_conv_wgg_v_1128960_s51, %c1128960) {kcert.stage = "s51_archived_conv_winograd_gemm_1"} : (memref<282240xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_wgg_gemm_4(%ws_conv_wgg_u_663552_s51, %ws_conv_wgg_v_1128960_s51, %ws_conv_wgg_m_2257920_s51, %c4608, %c490, %c144) {kcert.stage = "s51_archived_conv_winograd_gemm_2"} : (memref<663552xf32>, memref<1128960xf32>, memref<2257920xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_5(%ws_conv_wgg_m_2257920_s51, %s176, %s71, %c564480) {kcert.stage = "s51_archived_conv_winograd_gemm_3"} : (memref<2257920xf32>, memref<564480xf32>, memref<288xf32>, index) -> ()
    func.call @conv_im2col_1(%s173, %ws_conv_col_1015808_s52, %c1015808) {kcert.stage = "s52_archived_conv_gemm_0"} : (memref<1003520xf32>, memref<1015808xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_col_1015808_s52, %s72, %ws_conv_part_507904_s52, %c15872, %c32, %c64) {kcert.stage = "s52_archived_conv_gemm_1"} : (memref<1015808xf32>, memref<16384xf32>, memref<507904xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_507904_s52, %s177, %s73, %c320) {kcert.stage = "s52_archived_conv_gemm_2"} : (memref<507904xf32>, memref<62720xf32>, memref<32xf32>, index) -> ()
    func.call @conv_im2col_3(%s177, %ws_conv_col_1587200_s53, %c1587200) {kcert.stage = "s53_archived_conv_gemm_0"} : (memref<62720xf32>, memref<1587200xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_1587200_s53, %s74, %ws_conv_part_507904_s53, %c7936, %c64, %c200) {kcert.stage = "s53_archived_conv_gemm_1"} : (memref<1587200xf32>, memref<51200xf32>, memref<507904xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_507904_s53, %s178, %s75, %c640) {kcert.stage = "s53_archived_conv_gemm_2"} : (memref<507904xf32>, memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @pool_5(%s173, %s179, %c5120) {kcert.stage = "s54_archived_pool"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s76, %ws_conv_wrep_327680_s55, %c327680) {kcert.stage = "s55_archived_conv_grouped_gemm_0"} : (memref<32768xf32>, memref<327680xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_327680_s55, %s179, %s181, %c640, %c196, %c512) {kcert.stage = "s55_archived_conv_grouped_gemm_1"} : (memref<327680xf32>, memref<1003520xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @conv_epilogue_8(%s181, %s77, %c125440) {kcert.stage = "s55_archived_conv_grouped_gemm_2"} : (memref<125440xf32>, memref<64xf32>, index) -> ()
    func.call @cat_4(%s174, %s176, %s178, %s181, %s182, %c1034880) {kcert.stage = "s56_archived_cat"} : (memref<219520xf32>, memref<564480xf32>, memref<125440xf32>, memref<125440xf32>, memref<1034880xf32>, index) -> ()
    func.call @conv2d_11(%s182, %s78, %s183, %c2560) {kcert.stage = "s57_archived_conv_direct_0"} : (memref<1034880xf32>, memref<135168xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_epilogue_13(%s183, %s79, %c501760) {kcert.stage = "s57_archived_conv_direct_1"} : (memref<501760xf32>, memref<256xf32>, index) -> ()
    func.call @conv2d_12(%s182, %s80, %s184, %c1600) {kcert.stage = "s58_archived_conv_direct_0"} : (memref<1034880xf32>, memref<84480xf32>, memref<313600xf32>, index) -> ()
    func.call @conv_epilogue_9(%s184, %s81, %c313600) {kcert.stage = "s58_archived_conv_direct_1"} : (memref<313600xf32>, memref<160xf32>, index) -> ()
    func.call @conv_wgg_weight_6(%s82, %ws_conv_wgg_u_819200_s59, %c819200) {kcert.stage = "s59_archived_conv_winograd_gemm_0"} : (memref<460800xf32>, memref<819200xf32>, index) -> ()
    func.call @conv_wgg_input_6(%s184, %ws_conv_wgg_v_1254400_s59, %c1254400) {kcert.stage = "s59_archived_conv_winograd_gemm_1"} : (memref<313600xf32>, memref<1254400xf32>, index) -> ()
    func.call @conv_wgg_gemm_5(%ws_conv_wgg_u_819200_s59, %ws_conv_wgg_v_1254400_s59, %ws_conv_wgg_m_2508800_s59, %c5120, %c490, %c160) {kcert.stage = "s59_archived_conv_winograd_gemm_2"} : (memref<819200xf32>, memref<1254400xf32>, memref<2508800xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_6(%ws_conv_wgg_m_2508800_s59, %s185, %s83, %c627200) {kcert.stage = "s59_archived_conv_winograd_gemm_3"} : (memref<2508800xf32>, memref<627200xf32>, memref<320xf32>, index) -> ()
    func.call @conv_im2col_4(%s182, %ws_conv_col_1047552_s60, %c1047552) {kcert.stage = "s60_archived_conv_gemm_0"} : (memref<1034880xf32>, memref<1047552xf32>, index) -> ()
    func.call @split_partials_5(%ws_conv_col_1047552_s60, %s84, %ws_conv_part_507904_s60, %c15872, %c32, %c66) {kcert.stage = "s60_archived_conv_gemm_1"} : (memref<1047552xf32>, memref<16896xf32>, memref<507904xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_507904_s60, %s186, %s85, %c320) {kcert.stage = "s60_archived_conv_gemm_2"} : (memref<507904xf32>, memref<62720xf32>, memref<32xf32>, index) -> ()
    func.call @conv_pad_2(%s186, %ws_conv_pad_103680_s61, %c103680) {kcert.stage = "s61_archived_conv_direct_0"} : (memref<62720xf32>, memref<103680xf32>, index) -> ()
    func.call @conv2d_13(%ws_conv_pad_103680_s61, %s86, %s187, %c1280) {kcert.stage = "s61_archived_conv_direct_1"} : (memref<103680xf32>, memref<102400xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_epilogue_11(%s187, %s87, %c250880) {kcert.stage = "s61_archived_conv_direct_2"} : (memref<250880xf32>, memref<128xf32>, index) -> ()
    func.call @pool_6(%s182, %s188, %c5280) {kcert.stage = "s62_archived_pool"} : (memref<1034880xf32>, memref<1034880xf32>, index) -> ()
    func.call @conv_weight_replicate_5(%s88, %ws_conv_wrep_675840_s63, %c675840) {kcert.stage = "s63_archived_conv_grouped_gemm_0"} : (memref<67584xf32>, memref<675840xf32>, index) -> ()
    func.call @conv_grouped_gemm_6(%ws_conv_wrep_675840_s63, %s188, %s190, %c1280, %c196, %c528) {kcert.stage = "s63_archived_conv_grouped_gemm_1"} : (memref<675840xf32>, memref<1034880xf32>, memref<250880xf32>, index, index, index) -> ()
    func.call @conv_epilogue_11(%s190, %s89, %c250880) {kcert.stage = "s63_archived_conv_grouped_gemm_2"} : (memref<250880xf32>, memref<128xf32>, index) -> ()
    func.call @cat_5(%s183, %s185, %s187, %s190, %s191, %c1630720) {kcert.stage = "s64_archived_cat"} : (memref<501760xf32>, memref<627200xf32>, memref<250880xf32>, memref<250880xf32>, memref<1630720xf32>, index) -> ()
    func.call @pool_7(%s191, %s192, %c10) {kcert.stage = "s65_archived_pool"} : (memref<1630720xf32>, memref<407680xf32>, index) -> ()
    func.call @conv_im2col_5(%s192, %ws_conv_col_425984_s66, %c425984) {kcert.stage = "s66_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_6(%ws_conv_col_425984_s66, %s90, %ws_conv_part_524288_s66, %c2048, %c256, %c208) {kcert.stage = "s66_archived_conv_gemm_1"} : (memref<425984xf32>, memref<212992xf32>, memref<524288xf32>, index, index, index) -> ()
    func.call @conv_reduce_4(%ws_conv_part_524288_s66, %s194, %s91, %c2560) {kcert.stage = "s66_archived_conv_gemm_2"} : (memref<524288xf32>, memref<125440xf32>, memref<256xf32>, index) -> ()
    func.call @conv_im2col_5(%s192, %ws_conv_col_425984_s67, %c425984) {kcert.stage = "s67_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_7(%ws_conv_col_425984_s67, %s92, %ws_conv_part_327680_s67, %c2048, %c160, %c208) {kcert.stage = "s67_archived_conv_gemm_1"} : (memref<425984xf32>, memref<133120xf32>, memref<327680xf32>, index, index, index) -> ()
    func.call @conv_reduce_5(%ws_conv_part_327680_s67, %s195, %s93, %c1600) {kcert.stage = "s67_archived_conv_gemm_2"} : (memref<327680xf32>, memref<78400xf32>, memref<160xf32>, index) -> ()
    func.call @conv_wgg_weight_6(%s94, %ws_conv_wgg_u_819200_s68, %c819200) {kcert.stage = "s68_archived_conv_winograd_gemm_0"} : (memref<460800xf32>, memref<819200xf32>, index) -> ()
    func.call @conv_wgg_input_7(%s195, %ws_conv_wgg_v_409600_s68, %c409600) {kcert.stage = "s68_archived_conv_winograd_gemm_1"} : (memref<78400xf32>, memref<409600xf32>, index) -> ()
    func.call @conv_wgg_gemm_6(%ws_conv_wgg_u_819200_s68, %ws_conv_wgg_v_409600_s68, %ws_conv_wgg_m_819200_s68, %c5120, %c160, %c160) {kcert.stage = "s68_archived_conv_winograd_gemm_2"} : (memref<819200xf32>, memref<409600xf32>, memref<819200xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_7(%ws_conv_wgg_m_819200_s68, %s196, %s95, %c156800) {kcert.stage = "s68_archived_conv_winograd_gemm_3"} : (memref<819200xf32>, memref<156800xf32>, memref<320xf32>, index) -> ()
    func.call @conv_im2col_5(%s192, %ws_conv_col_425984_s69, %c425984) {kcert.stage = "s69_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_8(%ws_conv_col_425984_s69, %s96, %ws_conv_part_131072_s69, %c4096, %c32, %c104) {kcert.stage = "s69_archived_conv_gemm_1"} : (memref<425984xf32>, memref<26624xf32>, memref<131072xf32>, index, index, index) -> ()
    func.call @conv_reduce_6(%ws_conv_part_131072_s69, %s197, %s97, %c320) {kcert.stage = "s69_archived_conv_gemm_2"} : (memref<131072xf32>, memref<15680xf32>, memref<32xf32>, index) -> ()
    func.call @conv_im2col_6(%s197, %ws_conv_col_409600_s70, %c409600) {kcert.stage = "s70_archived_conv_gemm_0"} : (memref<15680xf32>, memref<409600xf32>, index) -> ()
    func.call @split_partials_9(%ws_conv_col_409600_s70, %s98, %ws_conv_part_262144_s70, %c2048, %c128, %c200) {kcert.stage = "s70_archived_conv_gemm_1"} : (memref<409600xf32>, memref<102400xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_reduce_7(%ws_conv_part_262144_s70, %s198, %s99, %c1280) {kcert.stage = "s70_archived_conv_gemm_2"} : (memref<262144xf32>, memref<62720xf32>, memref<128xf32>, index) -> ()
    func.call @pool_8(%s192, %s199, %c10) {kcert.stage = "s71_archived_pool"} : (memref<407680xf32>, memref<407680xf32>, index) -> ()
    func.call @conv_im2col_5(%s199, %ws_conv_col_425984_s72, %c425984) {kcert.stage = "s72_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_10(%ws_conv_col_425984_s72, %s100, %ws_conv_part_262144_s72, %c2048, %c128, %c208) {kcert.stage = "s72_archived_conv_gemm_1"} : (memref<425984xf32>, memref<106496xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_reduce_7(%ws_conv_part_262144_s72, %s201, %s101, %c1280) {kcert.stage = "s72_archived_conv_gemm_2"} : (memref<262144xf32>, memref<62720xf32>, memref<128xf32>, index) -> ()
    func.call @cat_6(%s194, %s196, %s198, %s201, %s202, %c407680) {kcert.stage = "s73_archived_cat"} : (memref<125440xf32>, memref<156800xf32>, memref<62720xf32>, memref<62720xf32>, memref<407680xf32>, index) -> ()
    func.call @conv_im2col_5(%s202, %ws_conv_col_425984_s74, %c425984) {kcert.stage = "s74_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_11(%ws_conv_col_425984_s74, %s102, %ws_conv_part_393216_s74, %c1024, %c384, %c416) {kcert.stage = "s74_archived_conv_gemm_1"} : (memref<425984xf32>, memref<319488xf32>, memref<393216xf32>, index, index, index) -> ()
    func.call @conv_reduce_8(%ws_conv_part_393216_s74, %s203, %s103, %c3840) {kcert.stage = "s74_archived_conv_gemm_2"} : (memref<393216xf32>, memref<188160xf32>, memref<384xf32>, index) -> ()
    func.call @conv_im2col_5(%s202, %ws_conv_col_425984_s75, %c425984) {kcert.stage = "s75_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_12(%ws_conv_col_425984_s75, %s104, %ws_conv_part_393216_s75, %c2048, %c192, %c208) {kcert.stage = "s75_archived_conv_gemm_1"} : (memref<425984xf32>, memref<159744xf32>, memref<393216xf32>, index, index, index) -> ()
    func.call @conv_reduce_9(%ws_conv_part_393216_s75, %s204, %s105, %c1920) {kcert.stage = "s75_archived_conv_gemm_2"} : (memref<393216xf32>, memref<94080xf32>, memref<192xf32>, index) -> ()
    func.call @conv_wgg_weight_7(%s106, %ws_conv_wgg_u_1179648_s76, %c1179648) {kcert.stage = "s76_archived_conv_winograd_gemm_0"} : (memref<663552xf32>, memref<1179648xf32>, index) -> ()
    func.call @conv_wgg_input_8(%s204, %ws_conv_wgg_v_491520_s76, %c491520) {kcert.stage = "s76_archived_conv_winograd_gemm_1"} : (memref<94080xf32>, memref<491520xf32>, index) -> ()
    func.call @conv_wgg_gemm_7(%ws_conv_wgg_u_1179648_s76, %ws_conv_wgg_v_491520_s76, %ws_conv_wgg_m_983040_s76, %c6144, %c160, %c192) {kcert.stage = "s76_archived_conv_winograd_gemm_2"} : (memref<1179648xf32>, memref<491520xf32>, memref<983040xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_8(%ws_conv_wgg_m_983040_s76, %s205, %s107, %c188160) {kcert.stage = "s76_archived_conv_winograd_gemm_3"} : (memref<983040xf32>, memref<188160xf32>, memref<384xf32>, index) -> ()
    func.call @conv_im2col_5(%s202, %ws_conv_col_425984_s77, %c425984) {kcert.stage = "s77_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_13(%ws_conv_col_425984_s77, %s108, %ws_conv_part_196608_s77, %c4096, %c48, %c104) {kcert.stage = "s77_archived_conv_gemm_1"} : (memref<425984xf32>, memref<39936xf32>, memref<196608xf32>, index, index, index) -> ()
    func.call @conv_reduce_10(%ws_conv_part_196608_s77, %s206, %s109, %c480) {kcert.stage = "s77_archived_conv_gemm_2"} : (memref<196608xf32>, memref<23520xf32>, memref<48xf32>, index) -> ()
    func.call @conv_im2col_7(%s206, %ws_conv_col_614400_s78, %c614400) {kcert.stage = "s78_archived_conv_gemm_0"} : (memref<23520xf32>, memref<614400xf32>, index) -> ()
    func.call @split_partials_14(%ws_conv_col_614400_s78, %s110, %ws_conv_part_262144_s78, %c2048, %c128, %c300) {kcert.stage = "s78_archived_conv_gemm_1"} : (memref<614400xf32>, memref<153600xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_reduce_7(%ws_conv_part_262144_s78, %s207, %s111, %c1280) {kcert.stage = "s78_archived_conv_gemm_2"} : (memref<262144xf32>, memref<62720xf32>, memref<128xf32>, index) -> ()
    func.call @pool_8(%s202, %s208, %c10) {kcert.stage = "s79_archived_pool"} : (memref<407680xf32>, memref<407680xf32>, index) -> ()
    func.call @conv_im2col_5(%s208, %ws_conv_col_425984_s80, %c425984) {kcert.stage = "s80_archived_conv_gemm_0"} : (memref<407680xf32>, memref<425984xf32>, index) -> ()
    func.call @split_partials_10(%ws_conv_col_425984_s80, %s112, %ws_conv_part_262144_s80, %c2048, %c128, %c208) {kcert.stage = "s80_archived_conv_gemm_1"} : (memref<425984xf32>, memref<106496xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_reduce_7(%ws_conv_part_262144_s80, %s210, %s113, %c1280) {kcert.stage = "s80_archived_conv_gemm_2"} : (memref<262144xf32>, memref<62720xf32>, memref<128xf32>, index) -> ()
    func.call @cat_7(%s203, %s205, %s207, %s210, %s211, %c501760) {kcert.stage = "s81_archived_cat"} : (memref<188160xf32>, memref<188160xf32>, memref<62720xf32>, memref<62720xf32>, memref<501760xf32>, index) -> ()
    func.call @pool_9(%s211, %s212, %c10) {kcert.stage = "s82_archived_pool"} : (memref<501760xf32>, memref<10240xf32>, index) -> ()
    func.call @l3_addmm(%s212, %s114, %s213, %s115, %c10, %c1000, %c1024) {kcert.stage = "s83_archived_gemm_tiles"} : (memref<10240xf32>, memref<1024000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<1505280xf32>, %output: memref<18439680xf32>, %count: index) {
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
      %xl = memref.load %input[%address] : memref<1505280xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<18439680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<18439680xf32>, %b: memref<9408xf32>, %c: memref<8028160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 147 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 147 : index
    %rb = arith.constant 125440 : index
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
          %av = memref.load %a[%a_index] : memref<18439680xf32>
          %bv = memref.load %b[%b_index] : memref<9408xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<8028160xf32>, %out: memref<8028160xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c12544 : index
      %r = arith.divui %i, %c12544 : index
      %channel = arith.remui %r, %c64 : index
      %b = arith.divui %r, %c64 : index
      %bp0 = arith.muli %b, %c12544 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c64 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<8028160xf32>
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<8028160xf32>, %output: memref<2007040xf32>, %count: index) {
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
          %loaded = memref.load %input[%address] : memref<8028160xf32>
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
        memref.store %result, %output[%out_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate(%input: memref<4096xf32>, %output: memref<40960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c4096 : index
      %v = memref.load %input[%src] : memref<4096xf32>
      memref.store %v, %output[%i] : memref<40960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<40960xf32>, %b: memref<2007040xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 200704 : index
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
          %av = memref.load %a[%a_index] : memref<40960xf32>
          %bv = memref.load %b[%b_index] : memref<2007040xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<2007040xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3136 = arith.constant 3136 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<2007040xf32>
      %plane = arith.divui %i, %c3136 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight(%w: memref<110592xf32>, %u_00: memref<12288xf32>, %u_01: memref<12288xf32>, %u_02: memref<12288xf32>, %u_03: memref<12288xf32>, %u_10: memref<12288xf32>, %u_11: memref<12288xf32>, %u_12: memref<12288xf32>, %u_13: memref<12288xf32>, %u_20: memref<12288xf32>, %u_21: memref<12288xf32>, %u_22: memref<12288xf32>, %u_23: memref<12288xf32>, %u_30: memref<12288xf32>, %u_31: memref<12288xf32>, %u_32: memref<12288xf32>, %u_33: memref<12288xf32>, %count: index) {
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
      %g00 = memref.load %w[%wb] : memref<110592xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<110592xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<110592xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<110592xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<110592xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<110592xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<110592xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<110592xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<110592xf32>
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
      memref.store %g00, %u_00[%i] : memref<12288xf32>
      memref.store %u01, %u_01[%i] : memref<12288xf32>
      memref.store %u02, %u_02[%i] : memref<12288xf32>
      memref.store %g02, %u_03[%i] : memref<12288xf32>
      memref.store %t10, %u_10[%i] : memref<12288xf32>
      memref.store %u11, %u_11[%i] : memref<12288xf32>
      memref.store %u12, %u_12[%i] : memref<12288xf32>
      memref.store %t12, %u_13[%i] : memref<12288xf32>
      memref.store %t20, %u_20[%i] : memref<12288xf32>
      memref.store %u21, %u_21[%i] : memref<12288xf32>
      memref.store %u22, %u_22[%i] : memref<12288xf32>
      memref.store %t22, %u_23[%i] : memref<12288xf32>
      memref.store %g20, %u_30[%i] : memref<12288xf32>
      memref.store %u31, %u_31[%i] : memref<12288xf32>
      memref.store %u32, %u_32[%i] : memref<12288xf32>
      memref.store %g22, %u_33[%i] : memref<12288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input(%x: memref<2007040xf32>, %v_00: memref<501760xf32>, %v_01: memref<501760xf32>, %v_02: memref<501760xf32>, %v_03: memref<501760xf32>, %v_10: memref<501760xf32>, %v_11: memref<501760xf32>, %v_12: memref<501760xf32>, %v_13: memref<501760xf32>, %v_20: memref<501760xf32>, %v_21: memref<501760xf32>, %v_22: memref<501760xf32>, %v_23: memref<501760xf32>, %v_30: memref<501760xf32>, %v_31: memref<501760xf32>, %v_32: memref<501760xf32>, %v_33: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7840 = arith.constant 7840 : index
    %c28 = arith.constant 28 : index
    %c64 = arith.constant 64 : index
    %c3136 = arith.constant 3136 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c7840 : index
      %ic = arith.divui %i, %c7840 : index
      %tw = arith.remui %t, %c28 : index
      %r1 = arith.divui %t, %c28 : index
      %th = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %bc0 = arith.muli %b, %c64 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c3136 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c57 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c55 : index
      %ch0 = arith.remui %sh0, %c56 : index
      %oh0 = arith.muli %ch0, %c56 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c57 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c55 : index
      %ch1 = arith.remui %sh1, %c56 : index
      %oh1 = arith.muli %ch1, %c56 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c57 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c55 : index
      %ch2 = arith.remui %sh2, %c56 : index
      %oh2 = arith.muli %ch2, %c56 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c57 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c55 : index
      %ch3 = arith.remui %sh3, %c56 : index
      %oh3 = arith.muli %ch3, %c56 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c57 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c55 : index
      %cw0 = arith.remui %sw0, %c56 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c57 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c55 : index
      %cw1 = arith.remui %sw1, %c56 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c57 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c55 : index
      %cw2 = arith.remui %sw2, %c56 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c57 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c55 : index
      %cw3 = arith.remui %sw3, %c56 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<2007040xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<2007040xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<2007040xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<2007040xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<2007040xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<2007040xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<2007040xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<2007040xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<2007040xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<2007040xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<2007040xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<2007040xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<2007040xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<2007040xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<2007040xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<2007040xf32>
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
      memref.store %v00, %v_00[%i] : memref<501760xf32>
      memref.store %v01, %v_01[%i] : memref<501760xf32>
      memref.store %v02, %v_02[%i] : memref<501760xf32>
      memref.store %v03, %v_03[%i] : memref<501760xf32>
      memref.store %v10, %v_10[%i] : memref<501760xf32>
      memref.store %v11, %v_11[%i] : memref<501760xf32>
      memref.store %v12, %v_12[%i] : memref<501760xf32>
      memref.store %v13, %v_13[%i] : memref<501760xf32>
      memref.store %v20, %v_20[%i] : memref<501760xf32>
      memref.store %v21, %v_21[%i] : memref<501760xf32>
      memref.store %v22, %v_22[%i] : memref<501760xf32>
      memref.store %v23, %v_23[%i] : memref<501760xf32>
      memref.store %v30, %v_30[%i] : memref<501760xf32>
      memref.store %v31, %v_31[%i] : memref<501760xf32>
      memref.store %v32, %v_32[%i] : memref<501760xf32>
      memref.store %v33, %v_33[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane(%a: memref<12288xf32>, %b: memref<501760xf32>, %c: memref<1505280xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 7840 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<12288xf32>
          %bv = memref.load %b[%b_index] : memref<501760xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output(%m_00: memref<1505280xf32>, %m_01: memref<1505280xf32>, %m_02: memref<1505280xf32>, %m_03: memref<1505280xf32>, %m_10: memref<1505280xf32>, %m_11: memref<1505280xf32>, %m_12: memref<1505280xf32>, %m_13: memref<1505280xf32>, %m_20: memref<1505280xf32>, %m_21: memref<1505280xf32>, %m_22: memref<1505280xf32>, %m_23: memref<1505280xf32>, %m_30: memref<1505280xf32>, %m_31: memref<1505280xf32>, %m_32: memref<1505280xf32>, %m_33: memref<1505280xf32>, %out: memref<6021120xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c56 = arith.constant 56 : index
    %c192 = arith.constant 192 : index
    %c2 = arith.constant 2 : index
    %c28 = arith.constant 28 : index
    %c7840 = arith.constant 7840 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c56 : index
      %r1 = arith.divui %i, %c56 : index
      %oh = arith.remui %r1, %c56 : index
      %r2 = arith.divui %r1, %c56 : index
      %ch = arith.remui %r2, %c192 : index
      %b = arith.divui %r2, %c192 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c28 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c28 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c7840 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %m_00[%mb] : memref<1505280xf32>
      %m01 = memref.load %m_01[%mb] : memref<1505280xf32>
      %m02 = memref.load %m_02[%mb] : memref<1505280xf32>
      %m03 = memref.load %m_03[%mb] : memref<1505280xf32>
      %m10 = memref.load %m_10[%mb] : memref<1505280xf32>
      %m11 = memref.load %m_11[%mb] : memref<1505280xf32>
      %m12 = memref.load %m_12[%mb] : memref<1505280xf32>
      %m13 = memref.load %m_13[%mb] : memref<1505280xf32>
      %m20 = memref.load %m_20[%mb] : memref<1505280xf32>
      %m21 = memref.load %m_21[%mb] : memref<1505280xf32>
      %m22 = memref.load %m_22[%mb] : memref<1505280xf32>
      %m23 = memref.load %m_23[%mb] : memref<1505280xf32>
      %m30 = memref.load %m_30[%mb] : memref<1505280xf32>
      %m31 = memref.load %m_31[%mb] : memref<1505280xf32>
      %m32 = memref.load %m_32[%mb] : memref<1505280xf32>
      %m33 = memref.load %m_33[%mb] : memref<1505280xf32>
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
      %bv = memref.load %bias[%ch] : memref<192xf32>
      %biased = arith.addf %y, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<6021120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<6021120xf32>, %output: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 56 : index
    %width = arith.constant 56 : index
    %plane = arith.constant 3136 : index
    %outputs = arith.constant 784 : index
    %inner = arith.constant 784 : index
    %outer_pitch = arith.constant 3136 : index
    %output_width = arith.constant 28 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 55 : index
    %bias_w = arith.constant 55 : index
    %twice_height = arith.constant 112 : index
    %twice_width = arith.constant 112 : index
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
          %loaded = memref.load %input[%address] : memref<6021120xf32>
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
        memref.store %result, %output[%out_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<1505280xf32>, %weight: memref<12288xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 192 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<12288xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_0(%output: memref<501760xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<501760xf32>
      %plane = arith.divui %i, %c784 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_0(%input: memref<18432xf32>, %output: memref<184320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c18432 = arith.constant 18432 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c18432 : index
      %v = memref.load %input[%src] : memref<18432xf32>
      memref.store %v, %output[%i] : memref<184320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<184320xf32>, %b: memref<1505280xf32>, %c: memref<752640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 784 : index
    %rb = arith.constant 96 : index
    %sb = arith.constant 150528 : index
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
          %av = memref.load %a[%a_index] : memref<184320xf32>
          %bv = memref.load %b[%b_index] : memref<1505280xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_1(%output: memref<752640xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c96 = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<752640xf32>
      %plane = arith.divui %i, %c784 : index
      %channel = arith.remui %plane, %c96 : index
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_0(%w: memref<110592xf32>, %u: memref<196608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c12288 = arith.constant 12288 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c12288 : index
      %elem = arith.remui %i, %c12288 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<110592xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<110592xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<110592xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<110592xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<110592xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<110592xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<110592xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<110592xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<110592xf32>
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
      memref.store %u_res, %u[%i] : memref<196608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_0(%x: memref<752640xf32>, %v: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c188160 = arith.constant 188160 : index
    %c4 = arith.constant 4 : index
    %c1960 = arith.constant 1960 : index
    %c14 = arith.constant 14 : index
    %c96 = arith.constant 96 : index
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
      %xi = arith.divui %i, %c188160 : index
      %elem = arith.remui %i, %c188160 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c1960 : index
      %ic = arith.divui %elem, %c1960 : index
      %tw = arith.remui %t, %c14 : index
      %r1 = arith.divui %t, %c14 : index
      %th = arith.remui %r1, %c14 : index
      %b = arith.divui %r1, %c14 : index
      %bc0 = arith.muli %b, %c96 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<752640xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<752640xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<752640xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<752640xf32>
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
      memref.store %v_res, %v[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm(%a: memref<196608xf32>, %b: memref<3010560xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 1960 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 188160 : index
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
          %av = memref.load %a[%a_index] : memref<196608xf32>
          %bv = memref.load %b[%b_index] : memref<3010560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_0(%mws: memref<4014080xf32>, %out: memref<1003520xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c28 = arith.constant 28 : index
    %c128 = arith.constant 128 : index
    %c2 = arith.constant 2 : index
    %c14 = arith.constant 14 : index
    %c1960 = arith.constant 1960 : index
    %c250880 = arith.constant 250880 : index
    %c501760 = arith.constant 501760 : index
    %c752640 = arith.constant 752640 : index
    %c1003520 = arith.constant 1003520 : index
    %c1254400 = arith.constant 1254400 : index
    %c1505280 = arith.constant 1505280 : index
    %c1756160 = arith.constant 1756160 : index
    %c2007040 = arith.constant 2007040 : index
    %c2257920 = arith.constant 2257920 : index
    %c2508800 = arith.constant 2508800 : index
    %c2759680 = arith.constant 2759680 : index
    %c3010560 = arith.constant 3010560 : index
    %c3261440 = arith.constant 3261440 : index
    %c3512320 = arith.constant 3512320 : index
    %c3763200 = arith.constant 3763200 : index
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
      %mo = arith.muli %ch, %c1960 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<4014080xf32>
      %ma01 = arith.addi %mb, %c250880 : index
      %m01 = memref.load %mws[%ma01] : memref<4014080xf32>
      %ma02 = arith.addi %mb, %c501760 : index
      %m02 = memref.load %mws[%ma02] : memref<4014080xf32>
      %ma03 = arith.addi %mb, %c752640 : index
      %m03 = memref.load %mws[%ma03] : memref<4014080xf32>
      %ma10 = arith.addi %mb, %c1003520 : index
      %m10 = memref.load %mws[%ma10] : memref<4014080xf32>
      %ma11 = arith.addi %mb, %c1254400 : index
      %m11 = memref.load %mws[%ma11] : memref<4014080xf32>
      %ma12 = arith.addi %mb, %c1505280 : index
      %m12 = memref.load %mws[%ma12] : memref<4014080xf32>
      %ma13 = arith.addi %mb, %c1756160 : index
      %m13 = memref.load %mws[%ma13] : memref<4014080xf32>
      %ma20 = arith.addi %mb, %c2007040 : index
      %m20 = memref.load %mws[%ma20] : memref<4014080xf32>
      %ma21 = arith.addi %mb, %c2257920 : index
      %m21 = memref.load %mws[%ma21] : memref<4014080xf32>
      %ma22 = arith.addi %mb, %c2508800 : index
      %m22 = memref.load %mws[%ma22] : memref<4014080xf32>
      %ma23 = arith.addi %mb, %c2759680 : index
      %m23 = memref.load %mws[%ma23] : memref<4014080xf32>
      %ma30 = arith.addi %mb, %c3010560 : index
      %m30 = memref.load %mws[%ma30] : memref<4014080xf32>
      %ma31 = arith.addi %mb, %c3261440 : index
      %m31 = memref.load %mws[%ma31] : memref<4014080xf32>
      %ma32 = arith.addi %mb, %c3512320 : index
      %m32 = memref.load %mws[%ma32] : memref<4014080xf32>
      %ma33 = arith.addi %mb, %c3763200 : index
      %m33 = memref.load %mws[%ma33] : memref<4014080xf32>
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
      %bv = memref.load %bias[%ch] : memref<128xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<1505280xf32>, %weight: memref<3072xf32>, %output: memref<125440xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 192 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<3072xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_2(%output: memref<125440xf32>, %bias: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<125440xf32>
      %plane = arith.divui %i, %c784 : index
      %channel = arith.remui %plane, %c16 : index
      %bv = memref.load %bias[%channel] : memref<16xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_pad(%input: memref<125440xf32>, %output: memref<163840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c32 = arith.constant 32 : index
    %c2 = arith.constant 2 : index
    %c30 = arith.constant 30 : index
    %c26 = arith.constant 26 : index
    %c28 = arith.constant 28 : index
    %c784 = arith.constant 784 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %bc = arith.divui %i, %c1024 : index
      %rest = arith.remui %i, %c1024 : index
      %oh = arith.divui %rest, %c32 : index
      %ow = arith.remui %rest, %c32 : index
      %pc_h = arith.addi %oh, %zero : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c30 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c26 : index
      %ic_h = arith.remui %sh_h, %c28 : index
      %pc_w = arith.addi %ow, %zero : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c30 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c26 : index
      %ic_w = arith.remui %sh_w, %c28 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c784 : index
      %rowo = arith.muli %ic_h, %c28 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<125440xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<163840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<163840xf32>, %weight: memref<12800xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 1024 : index
    %batch_stride = arith.constant 16384 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 400 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 32 : index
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
          %x = memref.load %input[%address] : memref<163840xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<12800xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_3(%output: memref<250880xf32>, %bias: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<250880xf32>
      %plane = arith.divui %i, %c784 : index
      %channel = arith.remui %plane, %c32 : index
      %bv = memref.load %bias[%channel] : memref<32xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_1(%input: memref<1505280xf32>, %output: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 28 : index
    %width = arith.constant 28 : index
    %plane = arith.constant 784 : index
    %outputs = arith.constant 784 : index
    %inner = arith.constant 784 : index
    %outer_pitch = arith.constant 784 : index
    %output_width = arith.constant 28 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 27 : index
    %bias_w = arith.constant 27 : index
    %twice_height = arith.constant 56 : index
    %twice_width = arith.constant 56 : index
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
          %loaded = memref.load %input[%address] : memref<1505280xf32>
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
        memref.store %result, %output[%out_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_2(%input: memref<1505280xf32>, %weight: memref<6144xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 192 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<6144xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat(%in_0: memref<501760xf32>, %in_1: memref<1003520xf32>, %in_2: memref<250880xf32>, %in_3: memref<250880xf32>, %output: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c200704 = arith.constant 200704 : index
    %c784 = arith.constant 784 : index
    %c256 = arith.constant 256 : index
    %c64 = arith.constant 64 : index
    %c50176 = arith.constant 50176 : index
    %c128 = arith.constant 128 : index
    %c100352 = arith.constant 100352 : index
    %c32 = arith.constant 32 : index
    %c25088 = arith.constant 25088 : index
    %c224 = arith.constant 224 : index
    %c192 = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c200704 : index
      %cr = arith.divui %i, %c784 : index
      %c = arith.remui %cr, %c256 : index
      %r = arith.remui %i, %c784 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c64 : index
      %cb0 = arith.muli %lc0, %c784 : index
      %qb0 = arith.muli %q, %c50176 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<501760xf32>
      %sh1 = arith.addi %c, %c64 : index
      %lc1 = arith.remui %sh1, %c128 : index
      %cb1 = arith.muli %lc1, %c784 : index
      %qb1 = arith.muli %q, %c100352 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<1003520xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c32 : index
      %cb2 = arith.muli %lc2, %c784 : index
      %qb2 = arith.muli %q, %c25088 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<250880xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c32 : index
      %cb3 = arith.muli %lc3, %c784 : index
      %qb3 = arith.muli %q, %c25088 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<250880xf32>
      %lt2 = arith.cmpi ult, %c, %c224 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c192 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c64 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_1(%input: memref<32768xf32>, %output: memref<327680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c32768 : index
      %v = memref.load %input[%src] : memref<32768xf32>
      memref.store %v, %output[%i] : memref<327680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_1(%a: memref<327680xf32>, %b: memref<2007040xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 784 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 200704 : index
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
          %av = memref.load %a[%a_index] : memref<327680xf32>
          %bv = memref.load %b[%b_index] : memref<2007040xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_4(%output: memref<1003520xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<1003520xf32>
      %plane = arith.divui %i, %c784 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_1(%w: memref<221184xf32>, %u: memref<393216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c24576 = arith.constant 24576 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c24576 : index
      %elem = arith.remui %i, %c24576 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<221184xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<221184xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<221184xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<221184xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<221184xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<221184xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<221184xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<221184xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<221184xf32>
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
      memref.store %u_res, %u[%i] : memref<393216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_1(%x: memref<1003520xf32>, %v: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c250880 = arith.constant 250880 : index
    %c4 = arith.constant 4 : index
    %c1960 = arith.constant 1960 : index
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
      %xi = arith.divui %i, %c250880 : index
      %elem = arith.remui %i, %c250880 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c1960 : index
      %ic = arith.divui %elem, %c1960 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<1003520xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<1003520xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<1003520xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<1003520xf32>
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
      memref.store %v_res, %v[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_0(%a: memref<393216xf32>, %b: memref<4014080xf32>, %c: memref<6021120xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 1960 : index
    %rb = arith.constant 192 : index
    %sb = arith.constant 250880 : index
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
          %av = memref.load %a[%a_index] : memref<393216xf32>
          %bv = memref.load %b[%b_index] : memref<4014080xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<6021120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_1(%mws: memref<6021120xf32>, %out: memref<1505280xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c28 = arith.constant 28 : index
    %c192 = arith.constant 192 : index
    %c2 = arith.constant 2 : index
    %c14 = arith.constant 14 : index
    %c1960 = arith.constant 1960 : index
    %c376320 = arith.constant 376320 : index
    %c752640 = arith.constant 752640 : index
    %c1128960 = arith.constant 1128960 : index
    %c1505280 = arith.constant 1505280 : index
    %c1881600 = arith.constant 1881600 : index
    %c2257920 = arith.constant 2257920 : index
    %c2634240 = arith.constant 2634240 : index
    %c3010560 = arith.constant 3010560 : index
    %c3386880 = arith.constant 3386880 : index
    %c3763200 = arith.constant 3763200 : index
    %c4139520 = arith.constant 4139520 : index
    %c4515840 = arith.constant 4515840 : index
    %c4892160 = arith.constant 4892160 : index
    %c5268480 = arith.constant 5268480 : index
    %c5644800 = arith.constant 5644800 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c28 : index
      %r1 = arith.divui %i, %c28 : index
      %oh = arith.remui %r1, %c28 : index
      %r2 = arith.divui %r1, %c28 : index
      %ch = arith.remui %r2, %c192 : index
      %b = arith.divui %r2, %c192 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c14 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c14 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c1960 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<6021120xf32>
      %ma01 = arith.addi %mb, %c376320 : index
      %m01 = memref.load %mws[%ma01] : memref<6021120xf32>
      %ma02 = arith.addi %mb, %c752640 : index
      %m02 = memref.load %mws[%ma02] : memref<6021120xf32>
      %ma03 = arith.addi %mb, %c1128960 : index
      %m03 = memref.load %mws[%ma03] : memref<6021120xf32>
      %ma10 = arith.addi %mb, %c1505280 : index
      %m10 = memref.load %mws[%ma10] : memref<6021120xf32>
      %ma11 = arith.addi %mb, %c1881600 : index
      %m11 = memref.load %mws[%ma11] : memref<6021120xf32>
      %ma12 = arith.addi %mb, %c2257920 : index
      %m12 = memref.load %mws[%ma12] : memref<6021120xf32>
      %ma13 = arith.addi %mb, %c2634240 : index
      %m13 = memref.load %mws[%ma13] : memref<6021120xf32>
      %ma20 = arith.addi %mb, %c3010560 : index
      %m20 = memref.load %mws[%ma20] : memref<6021120xf32>
      %ma21 = arith.addi %mb, %c3386880 : index
      %m21 = memref.load %mws[%ma21] : memref<6021120xf32>
      %ma22 = arith.addi %mb, %c3763200 : index
      %m22 = memref.load %mws[%ma22] : memref<6021120xf32>
      %ma23 = arith.addi %mb, %c4139520 : index
      %m23 = memref.load %mws[%ma23] : memref<6021120xf32>
      %ma30 = arith.addi %mb, %c4515840 : index
      %m30 = memref.load %mws[%ma30] : memref<6021120xf32>
      %ma31 = arith.addi %mb, %c4892160 : index
      %m31 = memref.load %mws[%ma31] : memref<6021120xf32>
      %ma32 = arith.addi %mb, %c5268480 : index
      %m32 = memref.load %mws[%ma32] : memref<6021120xf32>
      %ma33 = arith.addi %mb, %c5644800 : index
      %m33 = memref.load %mws[%ma33] : memref<6021120xf32>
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
      %bv = memref.load %bias[%ch] : memref<192xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<2007040xf32>, %weight: memref<8192xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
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
          %w = memref.load %weight[%weight_index] : memref<8192xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_pad_0(%input: memref<250880xf32>, %output: memref<327680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c32 = arith.constant 32 : index
    %c2 = arith.constant 2 : index
    %c30 = arith.constant 30 : index
    %c26 = arith.constant 26 : index
    %c28 = arith.constant 28 : index
    %c784 = arith.constant 784 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %bc = arith.divui %i, %c1024 : index
      %rest = arith.remui %i, %c1024 : index
      %oh = arith.divui %rest, %c32 : index
      %ow = arith.remui %rest, %c32 : index
      %pc_h = arith.addi %oh, %zero : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c30 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c26 : index
      %ic_h = arith.remui %sh_h, %c28 : index
      %pc_w = arith.addi %ow, %zero : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c30 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c26 : index
      %ic_w = arith.remui %sh_w, %c28 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c784 : index
      %rowo = arith.muli %ic_h, %c28 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<250880xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<327680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<327680xf32>, %weight: memref<76800xf32>, %output: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 1024 : index
    %batch_stride = arith.constant 32768 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 800 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 32 : index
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
          %x = memref.load %input[%address] : memref<327680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<76800xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_2(%input: memref<2007040xf32>, %output: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 28 : index
    %width = arith.constant 28 : index
    %plane = arith.constant 784 : index
    %outputs = arith.constant 784 : index
    %inner = arith.constant 784 : index
    %outer_pitch = arith.constant 784 : index
    %output_width = arith.constant 28 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 27 : index
    %bias_w = arith.constant 27 : index
    %twice_height = arith.constant 56 : index
    %twice_width = arith.constant 56 : index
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
          %loaded = memref.load %input[%address] : memref<2007040xf32>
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
        memref.store %result, %output[%out_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_5(%input: memref<2007040xf32>, %weight: memref<16384xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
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
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_0(%in_0: memref<1003520xf32>, %in_1: memref<1505280xf32>, %in_2: memref<752640xf32>, %in_3: memref<501760xf32>, %output: memref<3763200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c376320 = arith.constant 376320 : index
    %c784 = arith.constant 784 : index
    %c480 = arith.constant 480 : index
    %c128 = arith.constant 128 : index
    %c100352 = arith.constant 100352 : index
    %c64 = arith.constant 64 : index
    %c192 = arith.constant 192 : index
    %c150528 = arith.constant 150528 : index
    %c96 = arith.constant 96 : index
    %c75264 = arith.constant 75264 : index
    %c32 = arith.constant 32 : index
    %c50176 = arith.constant 50176 : index
    %c416 = arith.constant 416 : index
    %c320 = arith.constant 320 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c376320 : index
      %cr = arith.divui %i, %c784 : index
      %c = arith.remui %cr, %c480 : index
      %r = arith.remui %i, %c784 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c784 : index
      %qb0 = arith.muli %q, %c100352 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<1003520xf32>
      %sh1 = arith.addi %c, %c64 : index
      %lc1 = arith.remui %sh1, %c192 : index
      %cb1 = arith.muli %lc1, %c784 : index
      %qb1 = arith.muli %q, %c150528 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<1505280xf32>
      %sh2 = arith.addi %c, %c64 : index
      %lc2 = arith.remui %sh2, %c96 : index
      %cb2 = arith.muli %lc2, %c784 : index
      %qb2 = arith.muli %q, %c75264 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<752640xf32>
      %sh3 = arith.addi %c, %c32 : index
      %lc3 = arith.remui %sh3, %c64 : index
      %cb3 = arith.muli %lc3, %c784 : index
      %qb3 = arith.muli %q, %c50176 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<501760xf32>
      %lt2 = arith.cmpi ult, %c, %c416 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c320 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<3763200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_3(%input: memref<3763200xf32>, %output: memref<940800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 28 : index
    %width = arith.constant 28 : index
    %plane = arith.constant 784 : index
    %outputs = arith.constant 196 : index
    %inner = arith.constant 196 : index
    %outer_pitch = arith.constant 784 : index
    %output_width = arith.constant 14 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 27 : index
    %bias_w = arith.constant 27 : index
    %twice_height = arith.constant 56 : index
    %twice_width = arith.constant 56 : index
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
          %loaded = memref.load %input[%address] : memref<3763200xf32>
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
        memref.store %result, %output[%out_index] : memref<940800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_6(%input: memref<940800xf32>, %weight: memref<92160xf32>, %output: memref<376320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 192 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 94080 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 480 : index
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
          %x = memref.load %input[%address] : memref<940800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<92160xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_5(%output: memref<376320xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c192 = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<376320xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c192 : index
      %bv = memref.load %bias[%channel] : memref<192xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_7(%input: memref<940800xf32>, %weight: memref<46080xf32>, %output: memref<188160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 94080 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 480 : index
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
          %x = memref.load %input[%address] : memref<940800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<46080xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<188160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_6(%output: memref<188160xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c96 = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<188160xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c96 : index
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_2(%w: memref<179712xf32>, %u: memref<319488xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c19968 = arith.constant 19968 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c19968 : index
      %elem = arith.remui %i, %c19968 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<179712xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<179712xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<179712xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<179712xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<179712xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<179712xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<179712xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<179712xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<179712xf32>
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
      memref.store %u_res, %u[%i] : memref<319488xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_2(%x: memref<188160xf32>, %v: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c47040 = arith.constant 47040 : index
    %c4 = arith.constant 4 : index
    %c490 = arith.constant 490 : index
    %c7 = arith.constant 7 : index
    %c96 = arith.constant 96 : index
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
      %xi = arith.divui %i, %c47040 : index
      %elem = arith.remui %i, %c47040 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c490 : index
      %ic = arith.divui %elem, %c490 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c96 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<188160xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<188160xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<188160xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<188160xf32>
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
      memref.store %v_res, %v[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_1(%a: memref<319488xf32>, %b: memref<752640xf32>, %c: memref<1630720xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 490 : index
    %rb = arith.constant 208 : index
    %sb = arith.constant 47040 : index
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
          %av = memref.load %a[%a_index] : memref<319488xf32>
          %bv = memref.load %b[%b_index] : memref<752640xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1630720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_2(%mws: memref<1630720xf32>, %out: memref<407680xf32>, %bias: memref<208xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c208 = arith.constant 208 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c490 = arith.constant 490 : index
    %c101920 = arith.constant 101920 : index
    %c203840 = arith.constant 203840 : index
    %c305760 = arith.constant 305760 : index
    %c407680 = arith.constant 407680 : index
    %c509600 = arith.constant 509600 : index
    %c611520 = arith.constant 611520 : index
    %c713440 = arith.constant 713440 : index
    %c815360 = arith.constant 815360 : index
    %c917280 = arith.constant 917280 : index
    %c1019200 = arith.constant 1019200 : index
    %c1121120 = arith.constant 1121120 : index
    %c1223040 = arith.constant 1223040 : index
    %c1324960 = arith.constant 1324960 : index
    %c1426880 = arith.constant 1426880 : index
    %c1528800 = arith.constant 1528800 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c14 : index
      %r1 = arith.divui %i, %c14 : index
      %oh = arith.remui %r1, %c14 : index
      %r2 = arith.divui %r1, %c14 : index
      %ch = arith.remui %r2, %c208 : index
      %b = arith.divui %r2, %c208 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c490 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<1630720xf32>
      %ma01 = arith.addi %mb, %c101920 : index
      %m01 = memref.load %mws[%ma01] : memref<1630720xf32>
      %ma02 = arith.addi %mb, %c203840 : index
      %m02 = memref.load %mws[%ma02] : memref<1630720xf32>
      %ma03 = arith.addi %mb, %c305760 : index
      %m03 = memref.load %mws[%ma03] : memref<1630720xf32>
      %ma10 = arith.addi %mb, %c407680 : index
      %m10 = memref.load %mws[%ma10] : memref<1630720xf32>
      %ma11 = arith.addi %mb, %c509600 : index
      %m11 = memref.load %mws[%ma11] : memref<1630720xf32>
      %ma12 = arith.addi %mb, %c611520 : index
      %m12 = memref.load %mws[%ma12] : memref<1630720xf32>
      %ma13 = arith.addi %mb, %c713440 : index
      %m13 = memref.load %mws[%ma13] : memref<1630720xf32>
      %ma20 = arith.addi %mb, %c815360 : index
      %m20 = memref.load %mws[%ma20] : memref<1630720xf32>
      %ma21 = arith.addi %mb, %c917280 : index
      %m21 = memref.load %mws[%ma21] : memref<1630720xf32>
      %ma22 = arith.addi %mb, %c1019200 : index
      %m22 = memref.load %mws[%ma22] : memref<1630720xf32>
      %ma23 = arith.addi %mb, %c1121120 : index
      %m23 = memref.load %mws[%ma23] : memref<1630720xf32>
      %ma30 = arith.addi %mb, %c1223040 : index
      %m30 = memref.load %mws[%ma30] : memref<1630720xf32>
      %ma31 = arith.addi %mb, %c1324960 : index
      %m31 = memref.load %mws[%ma31] : memref<1630720xf32>
      %ma32 = arith.addi %mb, %c1426880 : index
      %m32 = memref.load %mws[%ma32] : memref<1630720xf32>
      %ma33 = arith.addi %mb, %c1528800 : index
      %m33 = memref.load %mws[%ma33] : memref<1630720xf32>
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
      %bv = memref.load %bias[%ch] : memref<208xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<407680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_0(%input: memref<940800xf32>, %output: memref<952320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c480 = arith.constant 480 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c94080 = arith.constant 94080 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c480 : index
      %bp = arith.divui %i, %c480 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c94080 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %pc_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<940800xf32>
      memref.store %xl, %output[%i] : memref<952320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<952320xf32>, %b: memref<7680xf32>, %c: memref<253952xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 16 : index
    %pb = arith.constant 480 : index
    %rb = arith.constant 1984 : index
    %sb = arith.constant 60 : index
    %sa = arith.constant 60 : index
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
          %av = memref.load %a[%a_index] : memref<952320xf32>
          %bv = memref.load %b[%b_index] : memref<7680xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<253952xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<253952xf32>, %out: memref<31360xf32>, %bias: memref<16xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c16 = arith.constant 16 : index
    %c196 = arith.constant 196 : index
    %c31744 = arith.constant 31744 : index
    %c8 = arith.constant 8 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c16 : index
      %b = arith.divui %r, %c16 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c16 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c31744 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<253952xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<16xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<31360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_pad_1(%input: memref<31360xf32>, %output: memref<51840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c324 = arith.constant 324 : index
    %c18 = arith.constant 18 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c12 = arith.constant 12 : index
    %c14 = arith.constant 14 : index
    %c196 = arith.constant 196 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %bc = arith.divui %i, %c324 : index
      %rest = arith.remui %i, %c324 : index
      %oh = arith.divui %rest, %c18 : index
      %ow = arith.remui %rest, %c18 : index
      %pc_h = arith.addi %oh, %zero : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c16 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c12 : index
      %ic_h = arith.remui %sh_h, %c14 : index
      %pc_w = arith.addi %ow, %zero : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c16 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c12 : index
      %ic_w = arith.remui %sh_w, %c14 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<31360xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<51840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_8(%input: memref<51840xf32>, %weight: memref<19200xf32>, %output: memref<94080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 48 : index
    %plane = arith.constant 324 : index
    %batch_stride = arith.constant 5184 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 400 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 18 : index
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
          %x = memref.load %input[%address] : memref<51840xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<19200xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<94080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_7(%output: memref<94080xf32>, %bias: memref<48xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c48 = arith.constant 48 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<94080xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c48 : index
      %bv = memref.load %bias[%channel] : memref<48xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<94080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_4(%input: memref<940800xf32>, %output: memref<940800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 14 : index
    %width = arith.constant 14 : index
    %plane = arith.constant 196 : index
    %outputs = arith.constant 196 : index
    %inner = arith.constant 196 : index
    %outer_pitch = arith.constant 196 : index
    %output_width = arith.constant 14 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 13 : index
    %bias_w = arith.constant 13 : index
    %twice_height = arith.constant 28 : index
    %twice_width = arith.constant 28 : index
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
          %loaded = memref.load %input[%address] : memref<940800xf32>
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
        memref.store %result, %output[%out_index] : memref<940800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_2(%input: memref<30720xf32>, %output: memref<307200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c30720 = arith.constant 30720 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c30720 : index
      %v = memref.load %input[%src] : memref<30720xf32>
      memref.store %v, %output[%i] : memref<307200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_2(%a: memref<307200xf32>, %b: memref<940800xf32>, %c: memref<125440xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 94080 : index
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
          %av = memref.load %a[%a_index] : memref<307200xf32>
          %bv = memref.load %b[%b_index] : memref<940800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_8(%output: memref<125440xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<125440xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_1(%in_0: memref<376320xf32>, %in_1: memref<407680xf32>, %in_2: memref<94080xf32>, %in_3: memref<125440xf32>, %output: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    %c196 = arith.constant 196 : index
    %c512 = arith.constant 512 : index
    %c192 = arith.constant 192 : index
    %c37632 = arith.constant 37632 : index
    %c16 = arith.constant 16 : index
    %c208 = arith.constant 208 : index
    %c40768 = arith.constant 40768 : index
    %c32 = arith.constant 32 : index
    %c48 = arith.constant 48 : index
    %c9408 = arith.constant 9408 : index
    %c64 = arith.constant 64 : index
    %c12544 = arith.constant 12544 : index
    %c448 = arith.constant 448 : index
    %c400 = arith.constant 400 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c100352 : index
      %cr = arith.divui %i, %c196 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c196 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c192 : index
      %cb0 = arith.muli %lc0, %c196 : index
      %qb0 = arith.muli %q, %c37632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<376320xf32>
      %sh1 = arith.addi %c, %c16 : index
      %lc1 = arith.remui %sh1, %c208 : index
      %cb1 = arith.muli %lc1, %c196 : index
      %qb1 = arith.muli %q, %c40768 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<407680xf32>
      %sh2 = arith.addi %c, %c32 : index
      %lc2 = arith.remui %sh2, %c48 : index
      %cb2 = arith.muli %lc2, %c196 : index
      %qb2 = arith.muli %q, %c9408 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<94080xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c64 : index
      %cb3 = arith.muli %lc3, %c196 : index
      %qb3 = arith.muli %q, %c12544 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<125440xf32>
      %lt2 = arith.cmpi ult, %c, %c448 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c400 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c192 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_3(%input: memref<81920xf32>, %output: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c81920 = arith.constant 81920 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c81920 : index
      %v = memref.load %input[%src] : memref<81920xf32>
      memref.store %v, %output[%i] : memref<819200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_3(%a: memref<819200xf32>, %b: memref<1003520xf32>, %c: memref<313600xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 160 : index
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
          %av = memref.load %a[%a_index] : memref<819200xf32>
          %bv = memref.load %b[%b_index] : memref<1003520xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<313600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_9(%output: memref<313600xf32>, %bias: memref<160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c160 = arith.constant 160 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<313600xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c160 : index
      %bv = memref.load %bias[%channel] : memref<160xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<313600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_9(%input: memref<1003520xf32>, %weight: memref<57344xf32>, %output: memref<219520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 112 : index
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
          %w = memref.load %weight[%weight_index] : memref<57344xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<219520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_10(%output: memref<219520xf32>, %bias: memref<112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c112 = arith.constant 112 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<219520xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c112 : index
      %bv = memref.load %bias[%channel] : memref<112xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<219520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_3(%w: memref<225792xf32>, %u: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c25088 = arith.constant 25088 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c25088 : index
      %elem = arith.remui %i, %c25088 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<225792xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<225792xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<225792xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<225792xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<225792xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<225792xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<225792xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<225792xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<225792xf32>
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
      memref.store %u_res, %u[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_3(%x: memref<219520xf32>, %v: memref<878080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c54880 = arith.constant 54880 : index
    %c4 = arith.constant 4 : index
    %c490 = arith.constant 490 : index
    %c7 = arith.constant 7 : index
    %c112 = arith.constant 112 : index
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
      %xi = arith.divui %i, %c54880 : index
      %elem = arith.remui %i, %c54880 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c490 : index
      %ic = arith.divui %elem, %c490 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c112 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<219520xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<219520xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<219520xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<219520xf32>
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
      memref.store %v_res, %v[%i] : memref<878080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_2(%a: memref<401408xf32>, %b: memref<878080xf32>, %c: memref<1756160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 112 : index
    %n = arith.constant 490 : index
    %rb = arith.constant 224 : index
    %sb = arith.constant 54880 : index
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
          %av = memref.load %a[%a_index] : memref<401408xf32>
          %bv = memref.load %b[%b_index] : memref<878080xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1756160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_3(%mws: memref<1756160xf32>, %out: memref<439040xf32>, %bias: memref<224xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c224 = arith.constant 224 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c490 = arith.constant 490 : index
    %c109760 = arith.constant 109760 : index
    %c219520 = arith.constant 219520 : index
    %c329280 = arith.constant 329280 : index
    %c439040 = arith.constant 439040 : index
    %c548800 = arith.constant 548800 : index
    %c658560 = arith.constant 658560 : index
    %c768320 = arith.constant 768320 : index
    %c878080 = arith.constant 878080 : index
    %c987840 = arith.constant 987840 : index
    %c1097600 = arith.constant 1097600 : index
    %c1207360 = arith.constant 1207360 : index
    %c1317120 = arith.constant 1317120 : index
    %c1426880 = arith.constant 1426880 : index
    %c1536640 = arith.constant 1536640 : index
    %c1646400 = arith.constant 1646400 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c14 : index
      %r1 = arith.divui %i, %c14 : index
      %oh = arith.remui %r1, %c14 : index
      %r2 = arith.divui %r1, %c14 : index
      %ch = arith.remui %r2, %c224 : index
      %b = arith.divui %r2, %c224 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c490 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<1756160xf32>
      %ma01 = arith.addi %mb, %c109760 : index
      %m01 = memref.load %mws[%ma01] : memref<1756160xf32>
      %ma02 = arith.addi %mb, %c219520 : index
      %m02 = memref.load %mws[%ma02] : memref<1756160xf32>
      %ma03 = arith.addi %mb, %c329280 : index
      %m03 = memref.load %mws[%ma03] : memref<1756160xf32>
      %ma10 = arith.addi %mb, %c439040 : index
      %m10 = memref.load %mws[%ma10] : memref<1756160xf32>
      %ma11 = arith.addi %mb, %c548800 : index
      %m11 = memref.load %mws[%ma11] : memref<1756160xf32>
      %ma12 = arith.addi %mb, %c658560 : index
      %m12 = memref.load %mws[%ma12] : memref<1756160xf32>
      %ma13 = arith.addi %mb, %c768320 : index
      %m13 = memref.load %mws[%ma13] : memref<1756160xf32>
      %ma20 = arith.addi %mb, %c878080 : index
      %m20 = memref.load %mws[%ma20] : memref<1756160xf32>
      %ma21 = arith.addi %mb, %c987840 : index
      %m21 = memref.load %mws[%ma21] : memref<1756160xf32>
      %ma22 = arith.addi %mb, %c1097600 : index
      %m22 = memref.load %mws[%ma22] : memref<1756160xf32>
      %ma23 = arith.addi %mb, %c1207360 : index
      %m23 = memref.load %mws[%ma23] : memref<1756160xf32>
      %ma30 = arith.addi %mb, %c1317120 : index
      %m30 = memref.load %mws[%ma30] : memref<1756160xf32>
      %ma31 = arith.addi %mb, %c1426880 : index
      %m31 = memref.load %mws[%ma31] : memref<1756160xf32>
      %ma32 = arith.addi %mb, %c1536640 : index
      %m32 = memref.load %mws[%ma32] : memref<1756160xf32>
      %ma33 = arith.addi %mb, %c1646400 : index
      %m33 = memref.load %mws[%ma33] : memref<1756160xf32>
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
      %bv = memref.load %bias[%ch] : memref<224xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<439040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_1(%input: memref<1003520xf32>, %output: memref<1015808xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c512 = arith.constant 512 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c512 : index
      %bp = arith.divui %i, %c512 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c100352 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %pc_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<1003520xf32>
      memref.store %xl, %output[%i] : memref<1015808xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<1015808xf32>, %b: memref<12288xf32>, %c: memref<190464xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 24 : index
    %pb = arith.constant 512 : index
    %rb = arith.constant 1984 : index
    %sb = arith.constant 128 : index
    %sa = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<1015808xf32>
          %bv = memref.load %b[%b_index] : memref<12288xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<190464xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_1(%w: memref<190464xf32>, %out: memref<47040xf32>, %bias: memref<24xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c24 = arith.constant 24 : index
    %c196 = arith.constant 196 : index
    %c47616 = arith.constant 47616 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c24 : index
      %b = arith.divui %r, %c24 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c24 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c47616 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<190464xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<24xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<47040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_2(%input: memref<47040xf32>, %output: memref<1190400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c600 = arith.constant 600 : index
    %c14 = arith.constant 14 : index
    %c25 = arith.constant 25 : index
    %c5 = arith.constant 5 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c12 = arith.constant 12 : index
    %c4704 = arith.constant 4704 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c600 : index
      %bp = arith.divui %i, %c600 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c25 : index
      %tap = arith.remui %k, %c25 : index
      %kh = arith.divui %tap, %c5 : index
      %kw = arith.remui %tap, %c5 : index
      %pc_h = arith.addi %oh, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c16 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c12 : index
      %ic_h = arith.remui %sh_h, %c14 : index
      %pc_w = arith.addi %ow, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c16 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c12 : index
      %ic_w = arith.remui %sh_w, %c14 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c4704 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<47040xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<1190400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<1190400xf32>, %b: memref<38400xf32>, %c: memref<507904xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 600 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 600 : index
    %rb = arith.constant 1984 : index
    %sb = arith.constant 150 : index
    %sa = arith.constant 150 : index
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
          %av = memref.load %a[%a_index] : memref<1190400xf32>
          %bv = memref.load %b[%b_index] : memref<38400xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<507904xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_2(%w: memref<507904xf32>, %out: memref<125440xf32>, %bias: memref<64xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c64 = arith.constant 64 : index
    %c196 = arith.constant 196 : index
    %c126976 = arith.constant 126976 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c64 : index
      %b = arith.divui %r, %c64 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c64 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c126976 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<507904xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<64xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_5(%input: memref<1003520xf32>, %output: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 14 : index
    %width = arith.constant 14 : index
    %plane = arith.constant 196 : index
    %outputs = arith.constant 196 : index
    %inner = arith.constant 196 : index
    %outer_pitch = arith.constant 196 : index
    %output_width = arith.constant 14 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 13 : index
    %bias_w = arith.constant 13 : index
    %twice_height = arith.constant 28 : index
    %twice_width = arith.constant 28 : index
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
          %loaded = memref.load %input[%address] : memref<1003520xf32>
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
        memref.store %result, %output[%out_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_grouped_gemm_4(%a: memref<327680xf32>, %b: memref<1003520xf32>, %c: memref<125440xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 196 : index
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
          %av = memref.load %a[%a_index] : memref<327680xf32>
          %bv = memref.load %b[%b_index] : memref<1003520xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_2(%in_0: memref<313600xf32>, %in_1: memref<439040xf32>, %in_2: memref<125440xf32>, %in_3: memref<125440xf32>, %output: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    %c196 = arith.constant 196 : index
    %c512 = arith.constant 512 : index
    %c160 = arith.constant 160 : index
    %c31360 = arith.constant 31360 : index
    %c64 = arith.constant 64 : index
    %c224 = arith.constant 224 : index
    %c43904 = arith.constant 43904 : index
    %c12544 = arith.constant 12544 : index
    %c448 = arith.constant 448 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c100352 : index
      %cr = arith.divui %i, %c196 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c196 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c160 : index
      %cb0 = arith.muli %lc0, %c196 : index
      %qb0 = arith.muli %q, %c31360 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<313600xf32>
      %sh1 = arith.addi %c, %c64 : index
      %lc1 = arith.remui %sh1, %c224 : index
      %cb1 = arith.muli %lc1, %c196 : index
      %qb1 = arith.muli %q, %c43904 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<439040xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c64 : index
      %cb2 = arith.muli %lc2, %c196 : index
      %qb2 = arith.muli %q, %c12544 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<125440xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c64 : index
      %cb3 = arith.muli %lc3, %c196 : index
      %qb3 = arith.muli %q, %c12544 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<125440xf32>
      %lt2 = arith.cmpi ult, %c, %c448 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c384 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c160 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_4(%input: memref<65536xf32>, %output: memref<655360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c65536 : index
      %v = memref.load %input[%src] : memref<65536xf32>
      memref.store %v, %output[%i] : memref<655360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_5(%a: memref<655360xf32>, %b: memref<1003520xf32>, %c: memref<250880xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<655360xf32>
          %bv = memref.load %b[%b_index] : memref<1003520xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_11(%output: memref<250880xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<250880xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_4(%w: memref<294912xf32>, %u: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c32768 = arith.constant 32768 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c32768 : index
      %elem = arith.remui %i, %c32768 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<294912xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<294912xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<294912xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<294912xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<294912xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<294912xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<294912xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<294912xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<294912xf32>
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
      memref.store %u_res, %u[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_4(%x: memref<250880xf32>, %v: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c62720 = arith.constant 62720 : index
    %c4 = arith.constant 4 : index
    %c490 = arith.constant 490 : index
    %c7 = arith.constant 7 : index
    %c128 = arith.constant 128 : index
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
      %xi = arith.divui %i, %c62720 : index
      %elem = arith.remui %i, %c62720 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c490 : index
      %ic = arith.divui %elem, %c490 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c128 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<250880xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<250880xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<250880xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<250880xf32>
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
      memref.store %v_res, %v[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_3(%a: memref<524288xf32>, %b: memref<1003520xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 490 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 62720 : index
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
          %bv = memref.load %b[%b_index] : memref<1003520xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_4(%mws: memref<2007040xf32>, %out: memref<501760xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c490 = arith.constant 490 : index
    %c125440 = arith.constant 125440 : index
    %c250880 = arith.constant 250880 : index
    %c376320 = arith.constant 376320 : index
    %c501760 = arith.constant 501760 : index
    %c627200 = arith.constant 627200 : index
    %c752640 = arith.constant 752640 : index
    %c878080 = arith.constant 878080 : index
    %c1003520 = arith.constant 1003520 : index
    %c1128960 = arith.constant 1128960 : index
    %c1254400 = arith.constant 1254400 : index
    %c1379840 = arith.constant 1379840 : index
    %c1505280 = arith.constant 1505280 : index
    %c1630720 = arith.constant 1630720 : index
    %c1756160 = arith.constant 1756160 : index
    %c1881600 = arith.constant 1881600 : index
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
      %mo = arith.muli %ch, %c490 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<2007040xf32>
      %ma01 = arith.addi %mb, %c125440 : index
      %m01 = memref.load %mws[%ma01] : memref<2007040xf32>
      %ma02 = arith.addi %mb, %c250880 : index
      %m02 = memref.load %mws[%ma02] : memref<2007040xf32>
      %ma03 = arith.addi %mb, %c376320 : index
      %m03 = memref.load %mws[%ma03] : memref<2007040xf32>
      %ma10 = arith.addi %mb, %c501760 : index
      %m10 = memref.load %mws[%ma10] : memref<2007040xf32>
      %ma11 = arith.addi %mb, %c627200 : index
      %m11 = memref.load %mws[%ma11] : memref<2007040xf32>
      %ma12 = arith.addi %mb, %c752640 : index
      %m12 = memref.load %mws[%ma12] : memref<2007040xf32>
      %ma13 = arith.addi %mb, %c878080 : index
      %m13 = memref.load %mws[%ma13] : memref<2007040xf32>
      %ma20 = arith.addi %mb, %c1003520 : index
      %m20 = memref.load %mws[%ma20] : memref<2007040xf32>
      %ma21 = arith.addi %mb, %c1128960 : index
      %m21 = memref.load %mws[%ma21] : memref<2007040xf32>
      %ma22 = arith.addi %mb, %c1254400 : index
      %m22 = memref.load %mws[%ma22] : memref<2007040xf32>
      %ma23 = arith.addi %mb, %c1379840 : index
      %m23 = memref.load %mws[%ma23] : memref<2007040xf32>
      %ma30 = arith.addi %mb, %c1505280 : index
      %m30 = memref.load %mws[%ma30] : memref<2007040xf32>
      %ma31 = arith.addi %mb, %c1630720 : index
      %m31 = memref.load %mws[%ma31] : memref<2007040xf32>
      %ma32 = arith.addi %mb, %c1756160 : index
      %m32 = memref.load %mws[%ma32] : memref<2007040xf32>
      %ma33 = arith.addi %mb, %c1881600 : index
      %m33 = memref.load %mws[%ma33] : memref<2007040xf32>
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
      memref.store %biased, %out[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_3(%in_0: memref<250880xf32>, %in_1: memref<501760xf32>, %in_2: memref<125440xf32>, %in_3: memref<125440xf32>, %output: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    %c196 = arith.constant 196 : index
    %c512 = arith.constant 512 : index
    %c128 = arith.constant 128 : index
    %c25088 = arith.constant 25088 : index
    %c256 = arith.constant 256 : index
    %c50176 = arith.constant 50176 : index
    %c64 = arith.constant 64 : index
    %c12544 = arith.constant 12544 : index
    %c448 = arith.constant 448 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c100352 : index
      %cr = arith.divui %i, %c196 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c196 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c196 : index
      %qb0 = arith.muli %q, %c25088 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<250880xf32>
      %sh1 = arith.addi %c, %c128 : index
      %lc1 = arith.remui %sh1, %c256 : index
      %cb1 = arith.muli %lc1, %c196 : index
      %qb1 = arith.muli %q, %c50176 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<501760xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c64 : index
      %cb2 = arith.muli %lc2, %c196 : index
      %qb2 = arith.muli %q, %c12544 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<125440xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c64 : index
      %cb3 = arith.muli %lc3, %c196 : index
      %qb3 = arith.muli %q, %c12544 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<125440xf32>
      %lt2 = arith.cmpi ult, %c, %c448 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c384 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_10(%input: memref<1003520xf32>, %weight: memref<73728xf32>, %output: memref<282240xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 144 : index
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
          %w = memref.load %weight[%weight_index] : memref<73728xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<282240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_12(%output: memref<282240xf32>, %bias: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c144 = arith.constant 144 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<282240xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c144 : index
      %bv = memref.load %bias[%channel] : memref<144xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<282240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_5(%w: memref<373248xf32>, %u: memref<663552xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c41472 = arith.constant 41472 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c41472 : index
      %elem = arith.remui %i, %c41472 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<373248xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<373248xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<373248xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<373248xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<373248xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<373248xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<373248xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<373248xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<373248xf32>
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
      memref.store %u_res, %u[%i] : memref<663552xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_5(%x: memref<282240xf32>, %v: memref<1128960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c70560 = arith.constant 70560 : index
    %c4 = arith.constant 4 : index
    %c490 = arith.constant 490 : index
    %c7 = arith.constant 7 : index
    %c144 = arith.constant 144 : index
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
      %xi = arith.divui %i, %c70560 : index
      %elem = arith.remui %i, %c70560 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c490 : index
      %ic = arith.divui %elem, %c490 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c144 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<282240xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<282240xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<282240xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<282240xf32>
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
      memref.store %v_res, %v[%i] : memref<1128960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_4(%a: memref<663552xf32>, %b: memref<1128960xf32>, %c: memref<2257920xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 144 : index
    %n = arith.constant 490 : index
    %rb = arith.constant 288 : index
    %sb = arith.constant 70560 : index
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
          %av = memref.load %a[%a_index] : memref<663552xf32>
          %bv = memref.load %b[%b_index] : memref<1128960xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2257920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_5(%mws: memref<2257920xf32>, %out: memref<564480xf32>, %bias: memref<288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c288 = arith.constant 288 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c490 = arith.constant 490 : index
    %c141120 = arith.constant 141120 : index
    %c282240 = arith.constant 282240 : index
    %c423360 = arith.constant 423360 : index
    %c564480 = arith.constant 564480 : index
    %c705600 = arith.constant 705600 : index
    %c846720 = arith.constant 846720 : index
    %c987840 = arith.constant 987840 : index
    %c1128960 = arith.constant 1128960 : index
    %c1270080 = arith.constant 1270080 : index
    %c1411200 = arith.constant 1411200 : index
    %c1552320 = arith.constant 1552320 : index
    %c1693440 = arith.constant 1693440 : index
    %c1834560 = arith.constant 1834560 : index
    %c1975680 = arith.constant 1975680 : index
    %c2116800 = arith.constant 2116800 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c14 : index
      %r1 = arith.divui %i, %c14 : index
      %oh = arith.remui %r1, %c14 : index
      %r2 = arith.divui %r1, %c14 : index
      %ch = arith.remui %r2, %c288 : index
      %b = arith.divui %r2, %c288 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c490 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<2257920xf32>
      %ma01 = arith.addi %mb, %c141120 : index
      %m01 = memref.load %mws[%ma01] : memref<2257920xf32>
      %ma02 = arith.addi %mb, %c282240 : index
      %m02 = memref.load %mws[%ma02] : memref<2257920xf32>
      %ma03 = arith.addi %mb, %c423360 : index
      %m03 = memref.load %mws[%ma03] : memref<2257920xf32>
      %ma10 = arith.addi %mb, %c564480 : index
      %m10 = memref.load %mws[%ma10] : memref<2257920xf32>
      %ma11 = arith.addi %mb, %c705600 : index
      %m11 = memref.load %mws[%ma11] : memref<2257920xf32>
      %ma12 = arith.addi %mb, %c846720 : index
      %m12 = memref.load %mws[%ma12] : memref<2257920xf32>
      %ma13 = arith.addi %mb, %c987840 : index
      %m13 = memref.load %mws[%ma13] : memref<2257920xf32>
      %ma20 = arith.addi %mb, %c1128960 : index
      %m20 = memref.load %mws[%ma20] : memref<2257920xf32>
      %ma21 = arith.addi %mb, %c1270080 : index
      %m21 = memref.load %mws[%ma21] : memref<2257920xf32>
      %ma22 = arith.addi %mb, %c1411200 : index
      %m22 = memref.load %mws[%ma22] : memref<2257920xf32>
      %ma23 = arith.addi %mb, %c1552320 : index
      %m23 = memref.load %mws[%ma23] : memref<2257920xf32>
      %ma30 = arith.addi %mb, %c1693440 : index
      %m30 = memref.load %mws[%ma30] : memref<2257920xf32>
      %ma31 = arith.addi %mb, %c1834560 : index
      %m31 = memref.load %mws[%ma31] : memref<2257920xf32>
      %ma32 = arith.addi %mb, %c1975680 : index
      %m32 = memref.load %mws[%ma32] : memref<2257920xf32>
      %ma33 = arith.addi %mb, %c2116800 : index
      %m33 = memref.load %mws[%ma33] : memref<2257920xf32>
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
      %bv = memref.load %bias[%ch] : memref<288xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<564480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<1015808xf32>, %b: memref<16384xf32>, %c: memref<507904xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 512 : index
    %rb = arith.constant 1984 : index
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
          %av = memref.load %a[%a_index] : memref<1015808xf32>
          %bv = memref.load %b[%b_index] : memref<16384xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<507904xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_3(%w: memref<507904xf32>, %out: memref<62720xf32>, %bias: memref<32xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c32 = arith.constant 32 : index
    %c196 = arith.constant 196 : index
    %c63488 = arith.constant 63488 : index
    %c8 = arith.constant 8 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c32 : index
      %b = arith.divui %r, %c32 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c32 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c63488 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<507904xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<32xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<62720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_3(%input: memref<62720xf32>, %output: memref<1587200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c800 = arith.constant 800 : index
    %c14 = arith.constant 14 : index
    %c25 = arith.constant 25 : index
    %c5 = arith.constant 5 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c12 = arith.constant 12 : index
    %c6272 = arith.constant 6272 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c800 : index
      %bp = arith.divui %i, %c800 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c25 : index
      %tap = arith.remui %k, %c25 : index
      %kh = arith.divui %tap, %c5 : index
      %kw = arith.remui %tap, %c5 : index
      %pc_h = arith.addi %oh, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c16 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c12 : index
      %ic_h = arith.remui %sh_h, %c14 : index
      %pc_w = arith.addi %ow, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c16 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c12 : index
      %ic_w = arith.remui %sh_w, %c14 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c6272 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<62720xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<1587200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_4(%a: memref<1587200xf32>, %b: memref<51200xf32>, %c: memref<507904xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 800 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 800 : index
    %rb = arith.constant 1984 : index
    %sb = arith.constant 200 : index
    %sa = arith.constant 200 : index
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
          %av = memref.load %a[%a_index] : memref<1587200xf32>
          %bv = memref.load %b[%b_index] : memref<51200xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<507904xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_4(%in_0: memref<219520xf32>, %in_1: memref<564480xf32>, %in_2: memref<125440xf32>, %in_3: memref<125440xf32>, %output: memref<1034880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c103488 = arith.constant 103488 : index
    %c196 = arith.constant 196 : index
    %c528 = arith.constant 528 : index
    %c112 = arith.constant 112 : index
    %c21952 = arith.constant 21952 : index
    %c176 = arith.constant 176 : index
    %c288 = arith.constant 288 : index
    %c56448 = arith.constant 56448 : index
    %c48 = arith.constant 48 : index
    %c64 = arith.constant 64 : index
    %c12544 = arith.constant 12544 : index
    %c464 = arith.constant 464 : index
    %c400 = arith.constant 400 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c103488 : index
      %cr = arith.divui %i, %c196 : index
      %c = arith.remui %cr, %c528 : index
      %r = arith.remui %i, %c196 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c112 : index
      %cb0 = arith.muli %lc0, %c196 : index
      %qb0 = arith.muli %q, %c21952 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<219520xf32>
      %sh1 = arith.addi %c, %c176 : index
      %lc1 = arith.remui %sh1, %c288 : index
      %cb1 = arith.muli %lc1, %c196 : index
      %qb1 = arith.muli %q, %c56448 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<564480xf32>
      %sh2 = arith.addi %c, %c48 : index
      %lc2 = arith.remui %sh2, %c64 : index
      %cb2 = arith.muli %lc2, %c196 : index
      %qb2 = arith.muli %q, %c12544 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<125440xf32>
      %sh3 = arith.addi %c, %c48 : index
      %lc3 = arith.remui %sh3, %c64 : index
      %cb3 = arith.muli %lc3, %c196 : index
      %qb3 = arith.muli %q, %c12544 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<125440xf32>
      %lt2 = arith.cmpi ult, %c, %c464 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c400 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c112 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1034880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_11(%input: memref<1034880xf32>, %weight: memref<135168xf32>, %output: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 103488 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 528 : index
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
          %x = memref.load %input[%address] : memref<1034880xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<135168xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_13(%output: memref<501760xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<501760xf32>
      %plane = arith.divui %i, %c196 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_12(%input: memref<1034880xf32>, %weight: memref<84480xf32>, %output: memref<313600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 160 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 103488 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 528 : index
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
          %x = memref.load %input[%address] : memref<1034880xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<84480xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<313600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_weight_6(%w: memref<460800xf32>, %u: memref<819200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c51200 = arith.constant 51200 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c51200 : index
      %elem = arith.remui %i, %c51200 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<460800xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<460800xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<460800xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<460800xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<460800xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<460800xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<460800xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<460800xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<460800xf32>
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
      memref.store %u_res, %u[%i] : memref<819200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_6(%x: memref<313600xf32>, %v: memref<1254400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c78400 = arith.constant 78400 : index
    %c4 = arith.constant 4 : index
    %c490 = arith.constant 490 : index
    %c7 = arith.constant 7 : index
    %c160 = arith.constant 160 : index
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
      %xi = arith.divui %i, %c78400 : index
      %elem = arith.remui %i, %c78400 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c490 : index
      %ic = arith.divui %elem, %c490 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c160 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<313600xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<313600xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<313600xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<313600xf32>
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
      memref.store %v_res, %v[%i] : memref<1254400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_5(%a: memref<819200xf32>, %b: memref<1254400xf32>, %c: memref<2508800xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 160 : index
    %n = arith.constant 490 : index
    %rb = arith.constant 320 : index
    %sb = arith.constant 78400 : index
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
          %av = memref.load %a[%a_index] : memref<819200xf32>
          %bv = memref.load %b[%b_index] : memref<1254400xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2508800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_6(%mws: memref<2508800xf32>, %out: memref<627200xf32>, %bias: memref<320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c320 = arith.constant 320 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c490 = arith.constant 490 : index
    %c156800 = arith.constant 156800 : index
    %c313600 = arith.constant 313600 : index
    %c470400 = arith.constant 470400 : index
    %c627200 = arith.constant 627200 : index
    %c784000 = arith.constant 784000 : index
    %c940800 = arith.constant 940800 : index
    %c1097600 = arith.constant 1097600 : index
    %c1254400 = arith.constant 1254400 : index
    %c1411200 = arith.constant 1411200 : index
    %c1568000 = arith.constant 1568000 : index
    %c1724800 = arith.constant 1724800 : index
    %c1881600 = arith.constant 1881600 : index
    %c2038400 = arith.constant 2038400 : index
    %c2195200 = arith.constant 2195200 : index
    %c2352000 = arith.constant 2352000 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c14 : index
      %r1 = arith.divui %i, %c14 : index
      %oh = arith.remui %r1, %c14 : index
      %r2 = arith.divui %r1, %c14 : index
      %ch = arith.remui %r2, %c320 : index
      %b = arith.divui %r2, %c320 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c490 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<2508800xf32>
      %ma01 = arith.addi %mb, %c156800 : index
      %m01 = memref.load %mws[%ma01] : memref<2508800xf32>
      %ma02 = arith.addi %mb, %c313600 : index
      %m02 = memref.load %mws[%ma02] : memref<2508800xf32>
      %ma03 = arith.addi %mb, %c470400 : index
      %m03 = memref.load %mws[%ma03] : memref<2508800xf32>
      %ma10 = arith.addi %mb, %c627200 : index
      %m10 = memref.load %mws[%ma10] : memref<2508800xf32>
      %ma11 = arith.addi %mb, %c784000 : index
      %m11 = memref.load %mws[%ma11] : memref<2508800xf32>
      %ma12 = arith.addi %mb, %c940800 : index
      %m12 = memref.load %mws[%ma12] : memref<2508800xf32>
      %ma13 = arith.addi %mb, %c1097600 : index
      %m13 = memref.load %mws[%ma13] : memref<2508800xf32>
      %ma20 = arith.addi %mb, %c1254400 : index
      %m20 = memref.load %mws[%ma20] : memref<2508800xf32>
      %ma21 = arith.addi %mb, %c1411200 : index
      %m21 = memref.load %mws[%ma21] : memref<2508800xf32>
      %ma22 = arith.addi %mb, %c1568000 : index
      %m22 = memref.load %mws[%ma22] : memref<2508800xf32>
      %ma23 = arith.addi %mb, %c1724800 : index
      %m23 = memref.load %mws[%ma23] : memref<2508800xf32>
      %ma30 = arith.addi %mb, %c1881600 : index
      %m30 = memref.load %mws[%ma30] : memref<2508800xf32>
      %ma31 = arith.addi %mb, %c2038400 : index
      %m31 = memref.load %mws[%ma31] : memref<2508800xf32>
      %ma32 = arith.addi %mb, %c2195200 : index
      %m32 = memref.load %mws[%ma32] : memref<2508800xf32>
      %ma33 = arith.addi %mb, %c2352000 : index
      %m33 = memref.load %mws[%ma33] : memref<2508800xf32>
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
      %bv = memref.load %bias[%ch] : memref<320xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<627200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_4(%input: memref<1034880xf32>, %output: memref<1047552xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c528 = arith.constant 528 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c103488 = arith.constant 103488 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c528 : index
      %bp = arith.divui %i, %c528 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c103488 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %pc_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<1034880xf32>
      memref.store %xl, %output[%i] : memref<1047552xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<1047552xf32>, %b: memref<16896xf32>, %c: memref<507904xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 528 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 528 : index
    %rb = arith.constant 1984 : index
    %sb = arith.constant 66 : index
    %sa = arith.constant 66 : index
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
          %av = memref.load %a[%a_index] : memref<1047552xf32>
          %bv = memref.load %b[%b_index] : memref<16896xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<507904xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_pad_2(%input: memref<62720xf32>, %output: memref<103680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c324 = arith.constant 324 : index
    %c18 = arith.constant 18 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c12 = arith.constant 12 : index
    %c14 = arith.constant 14 : index
    %c196 = arith.constant 196 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %bc = arith.divui %i, %c324 : index
      %rest = arith.remui %i, %c324 : index
      %oh = arith.divui %rest, %c18 : index
      %ow = arith.remui %rest, %c18 : index
      %pc_h = arith.addi %oh, %zero : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c16 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c12 : index
      %ic_h = arith.remui %sh_h, %c14 : index
      %pc_w = arith.addi %ow, %zero : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c16 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c12 : index
      %ic_w = arith.remui %sh_w, %c14 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<62720xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<103680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_13(%input: memref<103680xf32>, %weight: memref<102400xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 324 : index
    %batch_stride = arith.constant 10368 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 800 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 18 : index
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
          %x = memref.load %input[%address] : memref<103680xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<102400xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_6(%input: memref<1034880xf32>, %output: memref<1034880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 14 : index
    %width = arith.constant 14 : index
    %plane = arith.constant 196 : index
    %outputs = arith.constant 196 : index
    %inner = arith.constant 196 : index
    %outer_pitch = arith.constant 196 : index
    %output_width = arith.constant 14 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 13 : index
    %bias_w = arith.constant 13 : index
    %twice_height = arith.constant 28 : index
    %twice_width = arith.constant 28 : index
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
          %loaded = memref.load %input[%address] : memref<1034880xf32>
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
        memref.store %result, %output[%out_index] : memref<1034880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_5(%input: memref<67584xf32>, %output: memref<675840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c67584 = arith.constant 67584 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c67584 : index
      %v = memref.load %input[%src] : memref<67584xf32>
      memref.store %v, %output[%i] : memref<675840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_6(%a: memref<675840xf32>, %b: memref<1034880xf32>, %c: memref<250880xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 528 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 103488 : index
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
          %av = memref.load %a[%a_index] : memref<675840xf32>
          %bv = memref.load %b[%b_index] : memref<1034880xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_5(%in_0: memref<501760xf32>, %in_1: memref<627200xf32>, %in_2: memref<250880xf32>, %in_3: memref<250880xf32>, %output: memref<1630720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c163072 = arith.constant 163072 : index
    %c196 = arith.constant 196 : index
    %c832 = arith.constant 832 : index
    %c256 = arith.constant 256 : index
    %c50176 = arith.constant 50176 : index
    %c64 = arith.constant 64 : index
    %c320 = arith.constant 320 : index
    %c62720 = arith.constant 62720 : index
    %c128 = arith.constant 128 : index
    %c25088 = arith.constant 25088 : index
    %c704 = arith.constant 704 : index
    %c576 = arith.constant 576 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c163072 : index
      %cr = arith.divui %i, %c196 : index
      %c = arith.remui %cr, %c832 : index
      %r = arith.remui %i, %c196 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c196 : index
      %qb0 = arith.muli %q, %c50176 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<501760xf32>
      %sh1 = arith.addi %c, %c64 : index
      %lc1 = arith.remui %sh1, %c320 : index
      %cb1 = arith.muli %lc1, %c196 : index
      %qb1 = arith.muli %q, %c62720 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<627200xf32>
      %sh2 = arith.addi %c, %c64 : index
      %lc2 = arith.remui %sh2, %c128 : index
      %cb2 = arith.muli %lc2, %c196 : index
      %qb2 = arith.muli %q, %c25088 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<250880xf32>
      %sh3 = arith.addi %c, %c64 : index
      %lc3 = arith.remui %sh3, %c128 : index
      %cb3 = arith.muli %lc3, %c196 : index
      %qb3 = arith.muli %q, %c25088 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<250880xf32>
      %lt2 = arith.cmpi ult, %c, %c704 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c576 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1630720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_7(%input: memref<1630720xf32>, %output: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 14 : index
    %width = arith.constant 14 : index
    %plane = arith.constant 196 : index
    %outputs = arith.constant 49 : index
    %inner = arith.constant 40768 : index
    %outer_pitch = arith.constant 163072 : index
    %output_width = arith.constant 7 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 13 : index
    %bias_w = arith.constant 13 : index
    %twice_height = arith.constant 28 : index
    %twice_width = arith.constant 28 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %neg_inf) -> (f32) {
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
          %biased_h = arith.addi %y, %bias_h : index
          %biased_w = arith.addi %x, %bias_w : index
          %safe_h = arith.remui %biased_h, %height : index
          %safe_w = arith.remui %biased_w, %width : index
          %safe_row = arith.muli %safe_h, %width : index
          %local = arith.addi %safe_row, %safe_w : index
          %address = arith.addi %plane_base, %local : index
          %top_pad = arith.cmpi ult, %biased_h, %height : index
          %bottom_pad = arith.cmpi uge, %biased_h, %twice_height : index
          %left_pad = arith.cmpi ult, %biased_w, %width : index
          %right_pad = arith.cmpi uge, %biased_w, %twice_width : index
          %invalid_h = arith.ori %top_pad, %bottom_pad : i1
          %invalid_w = arith.ori %left_pad, %right_pad : i1
          %invalid = arith.ori %invalid_h, %invalid_w : i1
          %loaded = memref.load %input[%address] : memref<1630720xf32>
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
        memref.store %result, %output[%out_index] : memref<407680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_5(%input: memref<407680xf32>, %output: memref<425984xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c832 = arith.constant 832 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c40768 = arith.constant 40768 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c832 : index
      %bp = arith.divui %i, %c832 : index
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
      %bb = arith.muli %b, %c40768 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<407680xf32>
      memref.store %xl, %output[%i] : memref<425984xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_6(%a: memref<425984xf32>, %b: memref<212992xf32>, %c: memref<524288xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 208 : index
    %sa = arith.constant 208 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<212992xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_4(%w: memref<524288xf32>, %out: memref<125440xf32>, %bias: memref<256xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c256 = arith.constant 256 : index
    %c49 = arith.constant 49 : index
    %c131072 = arith.constant 131072 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c256 : index
      %b = arith.divui %r, %c256 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c256 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c131072 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<524288xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<256xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_7(%a: memref<425984xf32>, %b: memref<133120xf32>, %c: memref<327680xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 160 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 208 : index
    %sa = arith.constant 208 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<133120xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<327680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_5(%w: memref<327680xf32>, %out: memref<78400xf32>, %bias: memref<160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c160 = arith.constant 160 : index
    %c49 = arith.constant 49 : index
    %c81920 = arith.constant 81920 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c160 : index
      %b = arith.divui %r, %c160 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c160 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c81920 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<327680xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<160xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<78400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_input_7(%x: memref<78400xf32>, %v: memref<409600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25600 = arith.constant 25600 : index
    %c4 = arith.constant 4 : index
    %c160 = arith.constant 160 : index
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
      %xi = arith.divui %i, %c25600 : index
      %elem = arith.remui %i, %c25600 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c160 : index
      %ic = arith.divui %elem, %c160 : index
      %tw = arith.remui %t, %c4 : index
      %r1 = arith.divui %t, %c4 : index
      %th = arith.remui %r1, %c4 : index
      %b = arith.divui %r1, %c4 : index
      %bc0 = arith.muli %b, %c160 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<78400xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<78400xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<78400xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<78400xf32>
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
      memref.store %v_res, %v[%i] : memref<409600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_6(%a: memref<819200xf32>, %b: memref<409600xf32>, %c: memref<819200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 160 : index
    %n = arith.constant 160 : index
    %rb = arith.constant 320 : index
    %sb = arith.constant 25600 : index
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
          %av = memref.load %a[%a_index] : memref<819200xf32>
          %bv = memref.load %b[%b_index] : memref<409600xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<819200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_7(%mws: memref<819200xf32>, %out: memref<156800xf32>, %bias: memref<320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c320 = arith.constant 320 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c160 = arith.constant 160 : index
    %c51200 = arith.constant 51200 : index
    %c102400 = arith.constant 102400 : index
    %c153600 = arith.constant 153600 : index
    %c204800 = arith.constant 204800 : index
    %c256000 = arith.constant 256000 : index
    %c307200 = arith.constant 307200 : index
    %c358400 = arith.constant 358400 : index
    %c409600 = arith.constant 409600 : index
    %c460800 = arith.constant 460800 : index
    %c512000 = arith.constant 512000 : index
    %c563200 = arith.constant 563200 : index
    %c614400 = arith.constant 614400 : index
    %c665600 = arith.constant 665600 : index
    %c716800 = arith.constant 716800 : index
    %c768000 = arith.constant 768000 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c7 : index
      %r1 = arith.divui %i, %c7 : index
      %oh = arith.remui %r1, %c7 : index
      %r2 = arith.divui %r1, %c7 : index
      %ch = arith.remui %r2, %c320 : index
      %b = arith.divui %r2, %c320 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c4 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c4 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c160 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<819200xf32>
      %ma01 = arith.addi %mb, %c51200 : index
      %m01 = memref.load %mws[%ma01] : memref<819200xf32>
      %ma02 = arith.addi %mb, %c102400 : index
      %m02 = memref.load %mws[%ma02] : memref<819200xf32>
      %ma03 = arith.addi %mb, %c153600 : index
      %m03 = memref.load %mws[%ma03] : memref<819200xf32>
      %ma10 = arith.addi %mb, %c204800 : index
      %m10 = memref.load %mws[%ma10] : memref<819200xf32>
      %ma11 = arith.addi %mb, %c256000 : index
      %m11 = memref.load %mws[%ma11] : memref<819200xf32>
      %ma12 = arith.addi %mb, %c307200 : index
      %m12 = memref.load %mws[%ma12] : memref<819200xf32>
      %ma13 = arith.addi %mb, %c358400 : index
      %m13 = memref.load %mws[%ma13] : memref<819200xf32>
      %ma20 = arith.addi %mb, %c409600 : index
      %m20 = memref.load %mws[%ma20] : memref<819200xf32>
      %ma21 = arith.addi %mb, %c460800 : index
      %m21 = memref.load %mws[%ma21] : memref<819200xf32>
      %ma22 = arith.addi %mb, %c512000 : index
      %m22 = memref.load %mws[%ma22] : memref<819200xf32>
      %ma23 = arith.addi %mb, %c563200 : index
      %m23 = memref.load %mws[%ma23] : memref<819200xf32>
      %ma30 = arith.addi %mb, %c614400 : index
      %m30 = memref.load %mws[%ma30] : memref<819200xf32>
      %ma31 = arith.addi %mb, %c665600 : index
      %m31 = memref.load %mws[%ma31] : memref<819200xf32>
      %ma32 = arith.addi %mb, %c716800 : index
      %m32 = memref.load %mws[%ma32] : memref<819200xf32>
      %ma33 = arith.addi %mb, %c768000 : index
      %m33 = memref.load %mws[%ma33] : memref<819200xf32>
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
      %bv = memref.load %bias[%ch] : memref<320xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<156800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_8(%a: memref<425984xf32>, %b: memref<26624xf32>, %c: memref<131072xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 104 : index
    %sa = arith.constant 104 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<26624xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<131072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_6(%w: memref<131072xf32>, %out: memref<15680xf32>, %bias: memref<32xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c16384 = arith.constant 16384 : index
    %c8 = arith.constant 8 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c32 : index
      %b = arith.divui %r, %c32 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c32 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c16384 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<131072xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<32xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<15680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_6(%input: memref<15680xf32>, %output: memref<409600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c800 = arith.constant 800 : index
    %c7 = arith.constant 7 : index
    %c25 = arith.constant 25 : index
    %c5 = arith.constant 5 : index
    %c2 = arith.constant 2 : index
    %c9 = arith.constant 9 : index
    %c1568 = arith.constant 1568 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c800 : index
      %bp = arith.divui %i, %c800 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c25 : index
      %tap = arith.remui %k, %c25 : index
      %kh = arith.divui %tap, %c5 : index
      %kw = arith.remui %tap, %c5 : index
      %pc_h = arith.addi %oh, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c9 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c5 : index
      %ic_h = arith.remui %sh_h, %c7 : index
      %pc_w = arith.addi %ow, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c9 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c5 : index
      %ic_w = arith.remui %sh_w, %c7 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c1568 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %ic_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<15680xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<409600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_9(%a: memref<409600xf32>, %b: memref<102400xf32>, %c: memref<262144xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 800 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 800 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 200 : index
    %sa = arith.constant 200 : index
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
          %av = memref.load %a[%a_index] : memref<409600xf32>
          %bv = memref.load %b[%b_index] : memref<102400xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_7(%w: memref<262144xf32>, %out: memref<62720xf32>, %bias: memref<128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c128 = arith.constant 128 : index
    %c49 = arith.constant 49 : index
    %c65536 = arith.constant 65536 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c128 : index
      %b = arith.divui %r, %c128 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c128 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c65536 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<262144xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<128xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<62720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_8(%input: memref<407680xf32>, %output: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 7 : index
    %width = arith.constant 7 : index
    %plane = arith.constant 49 : index
    %outputs = arith.constant 49 : index
    %inner = arith.constant 40768 : index
    %outer_pitch = arith.constant 40768 : index
    %output_width = arith.constant 7 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 6 : index
    %bias_w = arith.constant 6 : index
    %twice_height = arith.constant 14 : index
    %twice_width = arith.constant 14 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %neg_inf) -> (f32) {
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
          %biased_h = arith.addi %y, %bias_h : index
          %biased_w = arith.addi %x, %bias_w : index
          %safe_h = arith.remui %biased_h, %height : index
          %safe_w = arith.remui %biased_w, %width : index
          %safe_row = arith.muli %safe_h, %width : index
          %local = arith.addi %safe_row, %safe_w : index
          %address = arith.addi %plane_base, %local : index
          %top_pad = arith.cmpi ult, %biased_h, %height : index
          %bottom_pad = arith.cmpi uge, %biased_h, %twice_height : index
          %left_pad = arith.cmpi ult, %biased_w, %width : index
          %right_pad = arith.cmpi uge, %biased_w, %twice_width : index
          %invalid_h = arith.ori %top_pad, %bottom_pad : i1
          %invalid_w = arith.ori %left_pad, %right_pad : i1
          %invalid = arith.ori %invalid_h, %invalid_w : i1
          %loaded = memref.load %input[%address] : memref<407680xf32>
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
        memref.store %result, %output[%out_index] : memref<407680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_10(%a: memref<425984xf32>, %b: memref<106496xf32>, %c: memref<262144xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 208 : index
    %sa = arith.constant 208 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<106496xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_6(%in_0: memref<125440xf32>, %in_1: memref<156800xf32>, %in_2: memref<62720xf32>, %in_3: memref<62720xf32>, %output: memref<407680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c40768 = arith.constant 40768 : index
    %c49 = arith.constant 49 : index
    %c832 = arith.constant 832 : index
    %c256 = arith.constant 256 : index
    %c12544 = arith.constant 12544 : index
    %c64 = arith.constant 64 : index
    %c320 = arith.constant 320 : index
    %c15680 = arith.constant 15680 : index
    %c128 = arith.constant 128 : index
    %c6272 = arith.constant 6272 : index
    %c704 = arith.constant 704 : index
    %c576 = arith.constant 576 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c40768 : index
      %cr = arith.divui %i, %c49 : index
      %c = arith.remui %cr, %c832 : index
      %r = arith.remui %i, %c49 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c49 : index
      %qb0 = arith.muli %q, %c12544 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<125440xf32>
      %sh1 = arith.addi %c, %c64 : index
      %lc1 = arith.remui %sh1, %c320 : index
      %cb1 = arith.muli %lc1, %c49 : index
      %qb1 = arith.muli %q, %c15680 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<156800xf32>
      %sh2 = arith.addi %c, %c64 : index
      %lc2 = arith.remui %sh2, %c128 : index
      %cb2 = arith.muli %lc2, %c49 : index
      %qb2 = arith.muli %q, %c6272 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<62720xf32>
      %sh3 = arith.addi %c, %c64 : index
      %lc3 = arith.remui %sh3, %c128 : index
      %cb3 = arith.muli %lc3, %c49 : index
      %qb3 = arith.muli %q, %c6272 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<62720xf32>
      %lt2 = arith.cmpi ult, %c, %c704 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c576 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<407680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_11(%a: memref<425984xf32>, %b: memref<319488xf32>, %c: memref<393216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 416 : index
    %sa = arith.constant 416 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<319488xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<393216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_8(%w: memref<393216xf32>, %out: memref<188160xf32>, %bias: memref<384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c384 = arith.constant 384 : index
    %c49 = arith.constant 49 : index
    %c196608 = arith.constant 196608 : index
    %c2 = arith.constant 2 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c384 : index
      %b = arith.divui %r, %c384 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c384 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c2 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c196608 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<393216xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<384xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<188160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_12(%a: memref<425984xf32>, %b: memref<159744xf32>, %c: memref<393216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 208 : index
    %sa = arith.constant 208 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<159744xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<393216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_9(%w: memref<393216xf32>, %out: memref<94080xf32>, %bias: memref<192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c192 = arith.constant 192 : index
    %c49 = arith.constant 49 : index
    %c98304 = arith.constant 98304 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c192 : index
      %b = arith.divui %r, %c192 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c192 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c98304 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<393216xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<192xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<94080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_weight_7(%w: memref<663552xf32>, %u: memref<1179648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c73728 = arith.constant 73728 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c73728 : index
      %elem = arith.remui %i, %c73728 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<663552xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<663552xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<663552xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<663552xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<663552xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<663552xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<663552xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<663552xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<663552xf32>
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
      memref.store %u_res, %u[%i] : memref<1179648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_8(%x: memref<94080xf32>, %v: memref<491520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c30720 = arith.constant 30720 : index
    %c4 = arith.constant 4 : index
    %c160 = arith.constant 160 : index
    %c192 = arith.constant 192 : index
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
      %xi = arith.divui %i, %c30720 : index
      %elem = arith.remui %i, %c30720 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c160 : index
      %ic = arith.divui %elem, %c160 : index
      %tw = arith.remui %t, %c4 : index
      %r1 = arith.divui %t, %c4 : index
      %th = arith.remui %r1, %c4 : index
      %b = arith.divui %r1, %c4 : index
      %bc0 = arith.muli %b, %c192 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<94080xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<94080xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<94080xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<94080xf32>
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
      memref.store %v_res, %v[%i] : memref<491520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_7(%a: memref<1179648xf32>, %b: memref<491520xf32>, %c: memref<983040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 160 : index
    %rb = arith.constant 384 : index
    %sb = arith.constant 30720 : index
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
          %bv = memref.load %b[%b_index] : memref<491520xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<983040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_8(%mws: memref<983040xf32>, %out: memref<188160xf32>, %bias: memref<384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c384 = arith.constant 384 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c160 = arith.constant 160 : index
    %c61440 = arith.constant 61440 : index
    %c122880 = arith.constant 122880 : index
    %c184320 = arith.constant 184320 : index
    %c245760 = arith.constant 245760 : index
    %c307200 = arith.constant 307200 : index
    %c368640 = arith.constant 368640 : index
    %c430080 = arith.constant 430080 : index
    %c491520 = arith.constant 491520 : index
    %c552960 = arith.constant 552960 : index
    %c614400 = arith.constant 614400 : index
    %c675840 = arith.constant 675840 : index
    %c737280 = arith.constant 737280 : index
    %c798720 = arith.constant 798720 : index
    %c860160 = arith.constant 860160 : index
    %c921600 = arith.constant 921600 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c7 : index
      %r1 = arith.divui %i, %c7 : index
      %oh = arith.remui %r1, %c7 : index
      %r2 = arith.divui %r1, %c7 : index
      %ch = arith.remui %r2, %c384 : index
      %b = arith.divui %r2, %c384 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c4 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c4 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c160 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<983040xf32>
      %ma01 = arith.addi %mb, %c61440 : index
      %m01 = memref.load %mws[%ma01] : memref<983040xf32>
      %ma02 = arith.addi %mb, %c122880 : index
      %m02 = memref.load %mws[%ma02] : memref<983040xf32>
      %ma03 = arith.addi %mb, %c184320 : index
      %m03 = memref.load %mws[%ma03] : memref<983040xf32>
      %ma10 = arith.addi %mb, %c245760 : index
      %m10 = memref.load %mws[%ma10] : memref<983040xf32>
      %ma11 = arith.addi %mb, %c307200 : index
      %m11 = memref.load %mws[%ma11] : memref<983040xf32>
      %ma12 = arith.addi %mb, %c368640 : index
      %m12 = memref.load %mws[%ma12] : memref<983040xf32>
      %ma13 = arith.addi %mb, %c430080 : index
      %m13 = memref.load %mws[%ma13] : memref<983040xf32>
      %ma20 = arith.addi %mb, %c491520 : index
      %m20 = memref.load %mws[%ma20] : memref<983040xf32>
      %ma21 = arith.addi %mb, %c552960 : index
      %m21 = memref.load %mws[%ma21] : memref<983040xf32>
      %ma22 = arith.addi %mb, %c614400 : index
      %m22 = memref.load %mws[%ma22] : memref<983040xf32>
      %ma23 = arith.addi %mb, %c675840 : index
      %m23 = memref.load %mws[%ma23] : memref<983040xf32>
      %ma30 = arith.addi %mb, %c737280 : index
      %m30 = memref.load %mws[%ma30] : memref<983040xf32>
      %ma31 = arith.addi %mb, %c798720 : index
      %m31 = memref.load %mws[%ma31] : memref<983040xf32>
      %ma32 = arith.addi %mb, %c860160 : index
      %m32 = memref.load %mws[%ma32] : memref<983040xf32>
      %ma33 = arith.addi %mb, %c921600 : index
      %m33 = memref.load %mws[%ma33] : memref<983040xf32>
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
      %bv = memref.load %bias[%ch] : memref<384xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_13(%a: memref<425984xf32>, %b: memref<39936xf32>, %c: memref<196608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 832 : index
    %n = arith.constant 48 : index
    %pb = arith.constant 832 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 104 : index
    %sa = arith.constant 104 : index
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
          %av = memref.load %a[%a_index] : memref<425984xf32>
          %bv = memref.load %b[%b_index] : memref<39936xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<196608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_10(%w: memref<196608xf32>, %out: memref<23520xf32>, %bias: memref<48xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c48 = arith.constant 48 : index
    %c49 = arith.constant 49 : index
    %c24576 = arith.constant 24576 : index
    %c8 = arith.constant 8 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c48 : index
      %b = arith.divui %r, %c48 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c48 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c24576 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<196608xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<48xf32>
        %biased = arith.addf %total, %bv : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %biased, %out[%oidx] : memref<23520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_7(%input: memref<23520xf32>, %output: memref<614400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c1200 = arith.constant 1200 : index
    %c7 = arith.constant 7 : index
    %c25 = arith.constant 25 : index
    %c5 = arith.constant 5 : index
    %c2 = arith.constant 2 : index
    %c9 = arith.constant 9 : index
    %c2352 = arith.constant 2352 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c1200 : index
      %bp = arith.divui %i, %c1200 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c25 : index
      %tap = arith.remui %k, %c25 : index
      %kh = arith.divui %tap, %c5 : index
      %kw = arith.remui %tap, %c5 : index
      %pc_h = arith.addi %oh, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c9 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c5 : index
      %ic_h = arith.remui %sh_h, %c7 : index
      %pc_w = arith.addi %ow, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c9 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c5 : index
      %ic_w = arith.remui %sh_w, %c7 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c2352 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %ic_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<23520xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<614400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_14(%a: memref<614400xf32>, %b: memref<153600xf32>, %c: memref<262144xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1200 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 1200 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 300 : index
    %sa = arith.constant 300 : index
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
          %av = memref.load %a[%a_index] : memref<614400xf32>
          %bv = memref.load %b[%b_index] : memref<153600xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_7(%in_0: memref<188160xf32>, %in_1: memref<188160xf32>, %in_2: memref<62720xf32>, %in_3: memref<62720xf32>, %output: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c49 = arith.constant 49 : index
    %c1024 = arith.constant 1024 : index
    %c384 = arith.constant 384 : index
    %c18816 = arith.constant 18816 : index
    %c128 = arith.constant 128 : index
    %c6272 = arith.constant 6272 : index
    %c896 = arith.constant 896 : index
    %c768 = arith.constant 768 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c50176 : index
      %cr = arith.divui %i, %c49 : index
      %c = arith.remui %cr, %c1024 : index
      %r = arith.remui %i, %c49 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c384 : index
      %cb0 = arith.muli %lc0, %c49 : index
      %qb0 = arith.muli %q, %c18816 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<188160xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c384 : index
      %cb1 = arith.muli %lc1, %c49 : index
      %qb1 = arith.muli %q, %c18816 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<188160xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c128 : index
      %cb2 = arith.muli %lc2, %c49 : index
      %qb2 = arith.muli %q, %c6272 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<62720xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c128 : index
      %cb3 = arith.muli %lc3, %c49 : index
      %qb3 = arith.muli %q, %c6272 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<62720xf32>
      %lt2 = arith.cmpi ult, %c, %c896 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c768 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c384 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_9(%input: memref<501760xf32>, %output: memref<10240xf32>, %count: index) {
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
