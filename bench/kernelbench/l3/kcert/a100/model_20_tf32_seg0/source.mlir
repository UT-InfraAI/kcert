module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s314: memref<1505280xf32>, %s0: memref<864xf32>, %s160: memref<1xi64>, %s163: memref<1xi64>, %s166: memref<1xi64>, %s169: memref<1xi64>, %s172: memref<1xi64>, %s175: memref<1xi64>, %s178: memref<1xi64>, %s181: memref<1xi64>, %s184: memref<1xi64>, %s187: memref<1xi64>, %s190: memref<1xi64>, %s193: memref<1xi64>, %s196: memref<1xi64>, %s199: memref<1xi64>, %s202: memref<1xi64>, %s205: memref<1xi64>, %s208: memref<1xi64>, %s211: memref<1xi64>, %s214: memref<1xi64>, %s217: memref<1xi64>, %s220: memref<1xi64>, %s223: memref<1xi64>, %s226: memref<1xi64>, %s229: memref<1xi64>, %s232: memref<1xi64>, %s235: memref<1xi64>, %s238: memref<1xi64>, %s241: memref<1xi64>, %s244: memref<1xi64>, %s247: memref<1xi64>, %s250: memref<1xi64>, %s253: memref<1xi64>, %s256: memref<1xi64>, %s259: memref<1xi64>, %s262: memref<1xi64>, %s265: memref<1xi64>, %s268: memref<1xi64>, %s271: memref<1xi64>, %s274: memref<1xi64>, %s277: memref<1xi64>, %s280: memref<1xi64>, %s283: memref<1xi64>, %s286: memref<1xi64>, %s289: memref<1xi64>, %s292: memref<1xi64>, %s295: memref<1xi64>, %s298: memref<1xi64>, %s301: memref<1xi64>, %s304: memref<1xi64>, %s307: memref<1xi64>, %s310: memref<1xi64>, %s313: memref<1xi64>, %s158: memref<32xf32>, %s159: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s3: memref<288xf32>, %s161: memref<32xf32>, %s162: memref<32xf32>, %s4: memref<32xf32>, %s5: memref<32xf32>, %s322: memref<4014080xf32>, %s6: memref<512xf32>, %ws_conv_nhwc_krsc_2048_s9: memref<2048xf32>, %s164: memref<16xf32>, %s165: memref<16xf32>, %s7: memref<16xf32>, %s8: memref<16xf32>, %s327: memref<2007040xf32>, %s9: memref<1536xf32>, %s167: memref<96xf32>, %s168: memref<96xf32>, %s10: memref<96xf32>, %s11: memref<96xf32>, %s12: memref<864xf32>, %s170: memref<96xf32>, %s171: memref<96xf32>, %s13: memref<96xf32>, %s14: memref<96xf32>, %s337: memref<3010560xf32>, %s15: memref<2304xf32>, %ws_conv_nhwc_krsc_6144_s20: memref<6144xf32>, %s173: memref<24xf32>, %s174: memref<24xf32>, %s16: memref<24xf32>, %s17: memref<24xf32>, %s342: memref<752640xf32>, %s18: memref<3456xf32>, %s176: memref<144xf32>, %s177: memref<144xf32>, %s19: memref<144xf32>, %s20: memref<144xf32>, %s21: memref<1296xf32>, %s179: memref<144xf32>, %s180: memref<144xf32>, %s22: memref<144xf32>, %s23: memref<144xf32>, %s352: memref<4515840xf32>, %s24: memref<3456xf32>, %ws_conv_nhwc_krsc_9216_s31: memref<9216xf32>, %s182: memref<24xf32>, %s183: memref<24xf32>, %s25: memref<24xf32>, %s26: memref<24xf32>, %s357: memref<752640xf32>, %s27: memref<3456xf32>, %s185: memref<144xf32>, %s186: memref<144xf32>, %s28: memref<144xf32>, %s29: memref<144xf32>, %s30: memref<1296xf32>, %s188: memref<144xf32>, %s189: memref<144xf32>, %s31: memref<144xf32>, %s32: memref<144xf32>, %s367: memref<1128960xf32>, %s33: memref<4608xf32>, %ws_conv_nhwc_krsc_9216_s42: memref<9216xf32>, %s191: memref<32xf32>, %s192: memref<32xf32>, %s34: memref<32xf32>, %s35: memref<32xf32>, %s372: memref<250880xf32>, %s36: memref<6144xf32>, %s194: memref<192xf32>, %s195: memref<192xf32>, %s37: memref<192xf32>, %s38: memref<192xf32>, %s39: memref<1728xf32>, %s197: memref<192xf32>, %s198: memref<192xf32>, %s40: memref<192xf32>, %s41: memref<192xf32>, %s382: memref<1505280xf32>, %s42: memref<6144xf32>, %ws_conv_nhwc_krsc_12288_s53: memref<12288xf32>, %s200: memref<32xf32>, %s201: memref<32xf32>, %s43: memref<32xf32>, %s44: memref<32xf32>, %s387: memref<250880xf32>, %s45: memref<6144xf32>, %s203: memref<192xf32>, %s204: memref<192xf32>, %s46: memref<192xf32>, %s47: memref<192xf32>, %s48: memref<1728xf32>, %s206: memref<192xf32>, %s207: memref<192xf32>, %s49: memref<192xf32>, %s50: memref<192xf32>, %s397: memref<1505280xf32>, %s51: memref<6144xf32>, %ws_conv_nhwc_krsc_12288_s64: memref<12288xf32>, %s209: memref<32xf32>, %s210: memref<32xf32>, %s52: memref<32xf32>, %s53: memref<32xf32>, %s402: memref<250880xf32>, %s54: memref<6144xf32>, %s212: memref<192xf32>, %s213: memref<192xf32>, %s55: memref<192xf32>, %s56: memref<192xf32>, %s57: memref<1728xf32>, %s215: memref<192xf32>, %s216: memref<192xf32>, %s58: memref<192xf32>, %s59: memref<192xf32>, %s412: memref<376320xf32>, %s60: memref<12288xf32>, %s218: memref<64xf32>, %s219: memref<64xf32>, %s61: memref<64xf32>, %s62: memref<64xf32>, %s417: memref<125440xf32>, %s63: memref<24576xf32>, %s221: memref<384xf32>, %s222: memref<384xf32>, %s64: memref<384xf32>, %s65: memref<384xf32>, %s66: memref<3456xf32>, %s224: memref<384xf32>, %s225: memref<384xf32>, %s67: memref<384xf32>, %s68: memref<384xf32>, %s427: memref<752640xf32>, %s69: memref<24576xf32>, %s227: memref<64xf32>, %s228: memref<64xf32>, %s70: memref<64xf32>, %s71: memref<64xf32>, %s432: memref<125440xf32>, %s72: memref<24576xf32>, %s230: memref<384xf32>, %s231: memref<384xf32>, %s73: memref<384xf32>, %s74: memref<384xf32>, %s75: memref<3456xf32>, %s233: memref<384xf32>, %s234: memref<384xf32>, %s76: memref<384xf32>, %s77: memref<384xf32>, %s442: memref<752640xf32>, %s78: memref<24576xf32>, %s236: memref<64xf32>, %s237: memref<64xf32>, %s79: memref<64xf32>, %s80: memref<64xf32>, %s447: memref<125440xf32>, %s81: memref<24576xf32>, %s239: memref<384xf32>, %s240: memref<384xf32>, %s82: memref<384xf32>, %s83: memref<384xf32>, %s84: memref<3456xf32>, %s242: memref<384xf32>, %s243: memref<384xf32>, %s85: memref<384xf32>, %s86: memref<384xf32>, %s457: memref<752640xf32>, %s87: memref<24576xf32>, %s245: memref<64xf32>, %s246: memref<64xf32>, %s88: memref<64xf32>, %s89: memref<64xf32>, %s462: memref<125440xf32>, %s90: memref<24576xf32>, %s248: memref<384xf32>, %s249: memref<384xf32>, %s91: memref<384xf32>, %s92: memref<384xf32>, %s93: memref<3456xf32>, %s251: memref<384xf32>, %s252: memref<384xf32>, %s94: memref<384xf32>, %s95: memref<384xf32>, %s472: memref<752640xf32>, %s96: memref<36864xf32>, %s254: memref<96xf32>, %s255: memref<96xf32>, %s97: memref<96xf32>, %s98: memref<96xf32>, %s477: memref<188160xf32>, %s99: memref<55296xf32>, %s257: memref<576xf32>, %s258: memref<576xf32>, %s100: memref<576xf32>, %s101: memref<576xf32>, %s102: memref<5184xf32>, %s260: memref<576xf32>, %s261: memref<576xf32>, %s103: memref<576xf32>, %s104: memref<576xf32>, %s487: memref<1128960xf32>, %s105: memref<55296xf32>, %s263: memref<96xf32>, %s264: memref<96xf32>, %s106: memref<96xf32>, %s107: memref<96xf32>, %s492: memref<188160xf32>, %s108: memref<55296xf32>, %s266: memref<576xf32>, %s267: memref<576xf32>, %s109: memref<576xf32>, %s110: memref<576xf32>, %s111: memref<5184xf32>, %s269: memref<576xf32>, %s270: memref<576xf32>, %s112: memref<576xf32>, %s113: memref<576xf32>, %s502: memref<1128960xf32>, %s114: memref<55296xf32>, %s272: memref<96xf32>, %s273: memref<96xf32>, %s115: memref<96xf32>, %s116: memref<96xf32>, %s507: memref<188160xf32>, %s117: memref<55296xf32>, %s275: memref<576xf32>, %s276: memref<576xf32>, %s118: memref<576xf32>, %s119: memref<576xf32>, %s120: memref<5184xf32>, %s278: memref<576xf32>, %s279: memref<576xf32>, %s121: memref<576xf32>, %s122: memref<576xf32>, %s517: memref<282240xf32>, %s123: memref<92160xf32>, %s281: memref<160xf32>, %s282: memref<160xf32>, %s124: memref<160xf32>, %s125: memref<160xf32>, %s522: memref<78400xf32>, %s126: memref<153600xf32>, %s284: memref<960xf32>, %s285: memref<960xf32>, %s127: memref<960xf32>, %s128: memref<960xf32>, %s129: memref<8640xf32>, %s287: memref<960xf32>, %s288: memref<960xf32>, %s130: memref<960xf32>, %s131: memref<960xf32>, %s532: memref<470400xf32>, %s132: memref<153600xf32>, %s290: memref<160xf32>, %s291: memref<160xf32>, %s133: memref<160xf32>, %s134: memref<160xf32>, %s537: memref<78400xf32>, %s135: memref<153600xf32>, %s293: memref<960xf32>, %s294: memref<960xf32>, %s136: memref<960xf32>, %s137: memref<960xf32>, %s138: memref<8640xf32>, %s296: memref<960xf32>, %s297: memref<960xf32>, %s139: memref<960xf32>, %s140: memref<960xf32>, %s547: memref<470400xf32>, %s141: memref<153600xf32>, %s299: memref<160xf32>, %s300: memref<160xf32>, %s142: memref<160xf32>, %s143: memref<160xf32>, %s552: memref<78400xf32>, %s144: memref<153600xf32>, %s302: memref<960xf32>, %s303: memref<960xf32>, %s145: memref<960xf32>, %s146: memref<960xf32>, %s147: memref<8640xf32>, %s305: memref<960xf32>, %s306: memref<960xf32>, %s148: memref<960xf32>, %s149: memref<960xf32>, %s562: memref<470400xf32>, %s150: memref<307200xf32>, %s308: memref<320xf32>, %s309: memref<320xf32>, %s151: memref<320xf32>, %s152: memref<320xf32>, %s567: memref<156800xf32>, %s153: memref<409600xf32>, %s311: memref<1280xf32>, %s312: memref<1280xf32>, %s154: memref<1280xf32>, %s155: memref<1280xf32>, %s156: memref<1280000xf32>, %s157: memref<1000xf32>, %s576: memref<10000xf32>) {
    %c320 = arith.constant 320 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c4014080 = arith.constant 4014080 : index
    %c125440 = arith.constant 125440 : index
    %c2007040 = arith.constant 2007040 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c64 = arith.constant 64 : index
    %c16 = arith.constant 16 : index
    %c96 = arith.constant 96 : index
    %c256 = arith.constant 256 : index
    %c12042240 = arith.constant 12042240 : index
    %c1505280 = arith.constant 1505280 : index
    %c3010560 = arith.constant 3010560 : index
    %c224 = arith.constant 224 : index
    %c6144 = arith.constant 6144 : index
    %c31360 = arith.constant 31360 : index
    %c752640 = arith.constant 752640 : index
    %c24 = arith.constant 24 : index
    %c144 = arith.constant 144 : index
    %c4515840 = arith.constant 4515840 : index
    %c2257920 = arith.constant 2257920 : index
    %c9216 = arith.constant 9216 : index
    %c564480 = arith.constant 564480 : index
    %c1128960 = arith.constant 1128960 : index
    %c160 = arith.constant 160 : index
    %c7840 = arith.constant 7840 : index
    %c250880 = arith.constant 250880 : index
    %c192 = arith.constant 192 : index
    %c12288 = arith.constant 12288 : index
    %c188160 = arith.constant 188160 : index
    %c376320 = arith.constant 376320 : index
    %c5880 = arith.constant 5880 : index
    %c1960 = arith.constant 1960 : index
    %c384 = arith.constant 384 : index
    %c11760 = arith.constant 11760 : index
    %c576 = arith.constant 576 : index
    %c161280 = arith.constant 161280 : index
    %c282240 = arith.constant 282240 : index
    %c2940 = arith.constant 2940 : index
    %c78400 = arith.constant 78400 : index
    %c980 = arith.constant 980 : index
    %c960 = arith.constant 960 : index
    %c80 = arith.constant 80 : index
    %c470400 = arith.constant 470400 : index
    %c268800 = arith.constant 268800 : index
    %c156800 = arith.constant 156800 : index
    %c1280 = arith.constant 1280 : index
    %c627200 = arith.constant 627200 : index
    %c10 = arith.constant 10 : index
    %s315 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s318 = memref.alloc() : memref<32xf32>
    %s319 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s2 = memref.alloc() : memref<32xf32>
    %s317 = memref.alloc() : memref<4014080xf32>
    %ws_nhwc_s317_v1 = memref.alloc() : memref<4014080xf32>
    %ws_dw_nhwc_even_2007040_s5 = memref.alloc() : memref<2007040xf32>
    %ws_dw_nhwc_odd_2007040_s5 = memref.alloc() : memref<2007040xf32>
    %s320 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s6 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s6 = memref.alloc() : memref<16384xf32>
    %s323 = memref.alloc() : memref<32xf32>
    %s324 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s6 = memref.alloc() : memref<32xf32>
    %ws_conv_nhwc_part_8028160_s9 = memref.alloc() : memref<8028160xf32>
    %s325 = memref.alloc() : memref<2007040xf32>
    %ws_bn_8192_a_s10 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s10 = memref.alloc() : memref<8192xf32>
    %s328 = memref.alloc() : memref<16xf32>
    %s329 = memref.alloc() : memref<16xf32>
    %ws_bn_16_var_s10 = memref.alloc() : memref<16xf32>
    %s330 = memref.alloc() : memref<12042240xf32>
    %ws_bn_24576_a_s13 = memref.alloc() : memref<24576xf32>
    %ws_bn_24576_b_s13 = memref.alloc() : memref<24576xf32>
    %s333 = memref.alloc() : memref<96xf32>
    %s334 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s13 = memref.alloc() : memref<96xf32>
    %s332 = memref.alloc() : memref<12042240xf32>
    %ws_dw_nhwc_even_1505280_s16 = memref.alloc() : memref<1505280xf32>
    %ws_dw_nhwc_odd_1505280_s16 = memref.alloc() : memref<1505280xf32>
    %s335 = memref.alloc() : memref<3010560xf32>
    %ws_bn_21504_a_s17 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s17 = memref.alloc() : memref<21504xf32>
    %s338 = memref.alloc() : memref<96xf32>
    %s339 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s17 = memref.alloc() : memref<96xf32>
    %ws_conv_nhwc_part_2007040_s20 = memref.alloc() : memref<2007040xf32>
    %s340 = memref.alloc() : memref<752640xf32>
    %ws_bn_5376_a_s21 = memref.alloc() : memref<5376xf32>
    %ws_bn_5376_b_s21 = memref.alloc() : memref<5376xf32>
    %s343 = memref.alloc() : memref<24xf32>
    %s344 = memref.alloc() : memref<24xf32>
    %ws_bn_24_var_s21 = memref.alloc() : memref<24xf32>
    %s345 = memref.alloc() : memref<4515840xf32>
    %ws_bn_32256_a_s24 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s24 = memref.alloc() : memref<32256xf32>
    %s348 = memref.alloc() : memref<144xf32>
    %s349 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s24 = memref.alloc() : memref<144xf32>
    %s347 = memref.alloc() : memref<4515840xf32>
    %ws_dw_nhwc_even_2257920_s27 = memref.alloc() : memref<2257920xf32>
    %ws_dw_nhwc_odd_2257920_s27 = memref.alloc() : memref<2257920xf32>
    %s350 = memref.alloc() : memref<4515840xf32>
    %ws_bn_32256_a_s28 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s28 = memref.alloc() : memref<32256xf32>
    %s353 = memref.alloc() : memref<144xf32>
    %s354 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s28 = memref.alloc() : memref<144xf32>
    %ws_conv_nhwc_part_2007040_s31 = memref.alloc() : memref<2007040xf32>
    %s355 = memref.alloc() : memref<752640xf32>
    %ws_bn_5376_a_s32 = memref.alloc() : memref<5376xf32>
    %ws_bn_5376_b_s32 = memref.alloc() : memref<5376xf32>
    %s358 = memref.alloc() : memref<24xf32>
    %s359 = memref.alloc() : memref<24xf32>
    %ws_bn_24_var_s32 = memref.alloc() : memref<24xf32>
    %s360 = memref.alloc() : memref<4515840xf32>
    %ws_bn_32256_a_s35 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s35 = memref.alloc() : memref<32256xf32>
    %s363 = memref.alloc() : memref<144xf32>
    %s364 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s35 = memref.alloc() : memref<144xf32>
    %s362 = memref.alloc() : memref<4515840xf32>
    %ws_dw_nhwc_even_564480_s38 = memref.alloc() : memref<564480xf32>
    %ws_dw_nhwc_odd_564480_s38 = memref.alloc() : memref<564480xf32>
    %s365 = memref.alloc() : memref<1128960xf32>
    %ws_bn_23040_a_s39 = memref.alloc() : memref<23040xf32>
    %ws_bn_23040_b_s39 = memref.alloc() : memref<23040xf32>
    %s368 = memref.alloc() : memref<144xf32>
    %s369 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s39 = memref.alloc() : memref<144xf32>
    %ws_conv_nhwc_part_501760_s42 = memref.alloc() : memref<501760xf32>
    %s370 = memref.alloc() : memref<250880xf32>
    %ws_bn_5120_a_s43 = memref.alloc() : memref<5120xf32>
    %ws_bn_5120_b_s43 = memref.alloc() : memref<5120xf32>
    %s373 = memref.alloc() : memref<32xf32>
    %s374 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s43 = memref.alloc() : memref<32xf32>
    %s375 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s46 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s46 = memref.alloc() : memref<30720xf32>
    %s378 = memref.alloc() : memref<192xf32>
    %s379 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s46 = memref.alloc() : memref<192xf32>
    %s377 = memref.alloc() : memref<1505280xf32>
    %ws_dw_nhwc_even_752640_s49 = memref.alloc() : memref<752640xf32>
    %ws_dw_nhwc_odd_752640_s49 = memref.alloc() : memref<752640xf32>
    %s380 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s50 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s50 = memref.alloc() : memref<30720xf32>
    %s383 = memref.alloc() : memref<192xf32>
    %s384 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s50 = memref.alloc() : memref<192xf32>
    %ws_conv_nhwc_part_501760_s53 = memref.alloc() : memref<501760xf32>
    %s385 = memref.alloc() : memref<250880xf32>
    %ws_bn_5120_a_s54 = memref.alloc() : memref<5120xf32>
    %ws_bn_5120_b_s54 = memref.alloc() : memref<5120xf32>
    %s388 = memref.alloc() : memref<32xf32>
    %s389 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s54 = memref.alloc() : memref<32xf32>
    %s390 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s57 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s57 = memref.alloc() : memref<30720xf32>
    %s393 = memref.alloc() : memref<192xf32>
    %s394 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s57 = memref.alloc() : memref<192xf32>
    %s392 = memref.alloc() : memref<1505280xf32>
    %ws_dw_nhwc_even_752640_s60 = memref.alloc() : memref<752640xf32>
    %ws_dw_nhwc_odd_752640_s60 = memref.alloc() : memref<752640xf32>
    %s395 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s61 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s61 = memref.alloc() : memref<30720xf32>
    %s398 = memref.alloc() : memref<192xf32>
    %s399 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s61 = memref.alloc() : memref<192xf32>
    %ws_conv_nhwc_part_501760_s64 = memref.alloc() : memref<501760xf32>
    %s400 = memref.alloc() : memref<250880xf32>
    %ws_bn_5120_a_s65 = memref.alloc() : memref<5120xf32>
    %ws_bn_5120_b_s65 = memref.alloc() : memref<5120xf32>
    %s403 = memref.alloc() : memref<32xf32>
    %s404 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s65 = memref.alloc() : memref<32xf32>
    %s405 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s68 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s68 = memref.alloc() : memref<30720xf32>
    %s408 = memref.alloc() : memref<192xf32>
    %s409 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s68 = memref.alloc() : memref<192xf32>
    %s407 = memref.alloc() : memref<1505280xf32>
    %ws_dw_nhwc_even_188160_s71 = memref.alloc() : memref<188160xf32>
    %ws_dw_nhwc_odd_188160_s71 = memref.alloc() : memref<188160xf32>
    %s410 = memref.alloc() : memref<376320xf32>
    %s413 = memref.alloc() : memref<192xf32>
    %s414 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s72 = memref.alloc() : memref<192xf32>
    %ws_conv_nhwc_part_376320_s75 = memref.alloc() : memref<376320xf32>
    %s415 = memref.alloc() : memref<125440xf32>
    %s418 = memref.alloc() : memref<64xf32>
    %s419 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s76 = memref.alloc() : memref<64xf32>
    %s420 = memref.alloc() : memref<752640xf32>
    %s423 = memref.alloc() : memref<384xf32>
    %s424 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s79 = memref.alloc() : memref<384xf32>
    %s422 = memref.alloc() : memref<752640xf32>
    %ws_dw_nhwc_even_376320_s82 = memref.alloc() : memref<376320xf32>
    %ws_dw_nhwc_odd_376320_s82 = memref.alloc() : memref<376320xf32>
    %s425 = memref.alloc() : memref<752640xf32>
    %s428 = memref.alloc() : memref<384xf32>
    %s429 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s83 = memref.alloc() : memref<384xf32>
    %ws_conv_nhwc_part_752640_s86 = memref.alloc() : memref<752640xf32>
    %s430 = memref.alloc() : memref<125440xf32>
    %s433 = memref.alloc() : memref<64xf32>
    %s434 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s87 = memref.alloc() : memref<64xf32>
    %s435 = memref.alloc() : memref<752640xf32>
    %s438 = memref.alloc() : memref<384xf32>
    %s439 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s90 = memref.alloc() : memref<384xf32>
    %s437 = memref.alloc() : memref<752640xf32>
    %ws_dw_nhwc_even_376320_s93 = memref.alloc() : memref<376320xf32>
    %ws_dw_nhwc_odd_376320_s93 = memref.alloc() : memref<376320xf32>
    %s440 = memref.alloc() : memref<752640xf32>
    %s443 = memref.alloc() : memref<384xf32>
    %s444 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s94 = memref.alloc() : memref<384xf32>
    %ws_conv_nhwc_part_752640_s97 = memref.alloc() : memref<752640xf32>
    %s445 = memref.alloc() : memref<125440xf32>
    %s448 = memref.alloc() : memref<64xf32>
    %s449 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s98 = memref.alloc() : memref<64xf32>
    %s450 = memref.alloc() : memref<752640xf32>
    %s453 = memref.alloc() : memref<384xf32>
    %s454 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s101 = memref.alloc() : memref<384xf32>
    %s452 = memref.alloc() : memref<752640xf32>
    %ws_dw_nhwc_even_376320_s104 = memref.alloc() : memref<376320xf32>
    %ws_dw_nhwc_odd_376320_s104 = memref.alloc() : memref<376320xf32>
    %s455 = memref.alloc() : memref<752640xf32>
    %s458 = memref.alloc() : memref<384xf32>
    %s459 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s105 = memref.alloc() : memref<384xf32>
    %ws_conv_nhwc_part_752640_s108 = memref.alloc() : memref<752640xf32>
    %s460 = memref.alloc() : memref<125440xf32>
    %s463 = memref.alloc() : memref<64xf32>
    %s464 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s109 = memref.alloc() : memref<64xf32>
    %s465 = memref.alloc() : memref<752640xf32>
    %s468 = memref.alloc() : memref<384xf32>
    %s469 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s112 = memref.alloc() : memref<384xf32>
    %s467 = memref.alloc() : memref<752640xf32>
    %ws_dw_nhwc_even_376320_s115 = memref.alloc() : memref<376320xf32>
    %ws_dw_nhwc_odd_376320_s115 = memref.alloc() : memref<376320xf32>
    %s470 = memref.alloc() : memref<752640xf32>
    %s473 = memref.alloc() : memref<384xf32>
    %s474 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s116 = memref.alloc() : memref<384xf32>
    %ws_conv_nhwc_part_1128960_s119 = memref.alloc() : memref<1128960xf32>
    %s475 = memref.alloc() : memref<188160xf32>
    %s478 = memref.alloc() : memref<96xf32>
    %s479 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s120 = memref.alloc() : memref<96xf32>
    %s480 = memref.alloc() : memref<1128960xf32>
    %s483 = memref.alloc() : memref<576xf32>
    %s484 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s123 = memref.alloc() : memref<576xf32>
    %s482 = memref.alloc() : memref<1128960xf32>
    %ws_dw_nhwc_even_564480_s126 = memref.alloc() : memref<564480xf32>
    %ws_dw_nhwc_odd_564480_s126 = memref.alloc() : memref<564480xf32>
    %s485 = memref.alloc() : memref<1128960xf32>
    %s488 = memref.alloc() : memref<576xf32>
    %s489 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s127 = memref.alloc() : memref<576xf32>
    %ws_conv_nhwc_part_1128960_s130 = memref.alloc() : memref<1128960xf32>
    %s490 = memref.alloc() : memref<188160xf32>
    %s493 = memref.alloc() : memref<96xf32>
    %s494 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s131 = memref.alloc() : memref<96xf32>
    %s495 = memref.alloc() : memref<1128960xf32>
    %s498 = memref.alloc() : memref<576xf32>
    %s499 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s134 = memref.alloc() : memref<576xf32>
    %s497 = memref.alloc() : memref<1128960xf32>
    %ws_dw_nhwc_even_564480_s137 = memref.alloc() : memref<564480xf32>
    %ws_dw_nhwc_odd_564480_s137 = memref.alloc() : memref<564480xf32>
    %s500 = memref.alloc() : memref<1128960xf32>
    %s503 = memref.alloc() : memref<576xf32>
    %s504 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s138 = memref.alloc() : memref<576xf32>
    %ws_conv_nhwc_part_1128960_s141 = memref.alloc() : memref<1128960xf32>
    %s505 = memref.alloc() : memref<188160xf32>
    %s508 = memref.alloc() : memref<96xf32>
    %s509 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s142 = memref.alloc() : memref<96xf32>
    %s510 = memref.alloc() : memref<1128960xf32>
    %s513 = memref.alloc() : memref<576xf32>
    %s514 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s145 = memref.alloc() : memref<576xf32>
    %s512 = memref.alloc() : memref<1128960xf32>
    %ws_dw_nhwc_even_161280_s148 = memref.alloc() : memref<161280xf32>
    %ws_dw_nhwc_odd_161280_s148 = memref.alloc() : memref<161280xf32>
    %s515 = memref.alloc() : memref<282240xf32>
    %s518 = memref.alloc() : memref<576xf32>
    %s519 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s149 = memref.alloc() : memref<576xf32>
    %ws_conv_nhwc_part_470400_s152 = memref.alloc() : memref<470400xf32>
    %s520 = memref.alloc() : memref<78400xf32>
    %s523 = memref.alloc() : memref<160xf32>
    %s524 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s153 = memref.alloc() : memref<160xf32>
    %ws_conv_nhwc_part_940800_s155 = memref.alloc() : memref<940800xf32>
    %s525 = memref.alloc() : memref<470400xf32>
    %s528 = memref.alloc() : memref<960xf32>
    %s529 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s156 = memref.alloc() : memref<960xf32>
    %s527 = memref.alloc() : memref<470400xf32>
    %ws_dw_nhwc_even_268800_s159 = memref.alloc() : memref<268800xf32>
    %ws_dw_nhwc_odd_268800_s159 = memref.alloc() : memref<268800xf32>
    %s530 = memref.alloc() : memref<470400xf32>
    %s533 = memref.alloc() : memref<960xf32>
    %s534 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s160 = memref.alloc() : memref<960xf32>
    %ws_conv_nhwc_part_470400_s163 = memref.alloc() : memref<470400xf32>
    %s535 = memref.alloc() : memref<78400xf32>
    %s538 = memref.alloc() : memref<160xf32>
    %s539 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s164 = memref.alloc() : memref<160xf32>
    %ws_conv_nhwc_part_940800_s166 = memref.alloc() : memref<940800xf32>
    %s540 = memref.alloc() : memref<470400xf32>
    %s543 = memref.alloc() : memref<960xf32>
    %s544 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s167 = memref.alloc() : memref<960xf32>
    %s542 = memref.alloc() : memref<470400xf32>
    %ws_dw_nhwc_even_268800_s170 = memref.alloc() : memref<268800xf32>
    %ws_dw_nhwc_odd_268800_s170 = memref.alloc() : memref<268800xf32>
    %s545 = memref.alloc() : memref<470400xf32>
    %s548 = memref.alloc() : memref<960xf32>
    %s549 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s171 = memref.alloc() : memref<960xf32>
    %ws_conv_nhwc_part_470400_s174 = memref.alloc() : memref<470400xf32>
    %s550 = memref.alloc() : memref<78400xf32>
    %s553 = memref.alloc() : memref<160xf32>
    %s554 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s175 = memref.alloc() : memref<160xf32>
    %ws_conv_nhwc_part_940800_s177 = memref.alloc() : memref<940800xf32>
    %s555 = memref.alloc() : memref<470400xf32>
    %s558 = memref.alloc() : memref<960xf32>
    %s559 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s178 = memref.alloc() : memref<960xf32>
    %s557 = memref.alloc() : memref<470400xf32>
    %ws_dw_nhwc_even_268800_s181 = memref.alloc() : memref<268800xf32>
    %ws_dw_nhwc_odd_268800_s181 = memref.alloc() : memref<268800xf32>
    %s560 = memref.alloc() : memref<470400xf32>
    %s563 = memref.alloc() : memref<960xf32>
    %s564 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s182 = memref.alloc() : memref<960xf32>
    %ws_conv_nhwc_part_940800_s185 = memref.alloc() : memref<940800xf32>
    %s565 = memref.alloc() : memref<156800xf32>
    %s568 = memref.alloc() : memref<320xf32>
    %s569 = memref.alloc() : memref<320xf32>
    %ws_bn_320_var_s186 = memref.alloc() : memref<320xf32>
    %ws_conv_nhwc_part_1254400_s188 = memref.alloc() : memref<1254400xf32>
    %s570 = memref.alloc() : memref<627200xf32>
    %s573 = memref.alloc() : memref<1280xf32>
    %s574 = memref.alloc() : memref<1280xf32>
    %ws_bn_1280_var_s189 = memref.alloc() : memref<1280xf32>
    %s572 = memref.alloc() : memref<627200xf32>
    %ws_nchw_s572_v2 = memref.alloc() : memref<627200xf32>
    %s575 = memref.alloc() : memref<12800xf32>
    func.call @conv2d(%s314, %s0, %s315, %c320) {kcert.stage = "s0_nchw_conv"} : (memref<1505280xf32>, memref<864xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s160, %s163, %s166, %s169, %s172, %s175, %s178, %s181, %s184, %s187, %s190, %s193, %s196, %s199, %s202, %s205, %s208, %s211, %s214, %s217, %s220, %s223, %s226, %s229, %s232, %s235, %s238, %s241, %s244, %s247, %s250, %s253, %s256, %s259, %s262, %s265, %s268, %s271, %s274, %s277, %s280, %s283, %s286, %s289, %s292, %s295, %s298, %s301, %s304, %s307, %s310, %s313, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s315, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s315, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s318, %s319, %ws_bn_32_var_s2, %s158, %s159, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s315, %s318, %s319, %s1, %s2, %s317, %c4014080) {kcert.stage = "s3_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @to_nhwc(%s317, %ws_nhwc_s317_v1, %c125440) {kcert.stage = "s5_nhwc_depthwise_0"} : (memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @depthwise_pair(%ws_nhwc_s317_v1, %s3, %ws_dw_nhwc_even_2007040_s5, %ws_dw_nhwc_odd_2007040_s5, %c2007040) {kcert.stage = "s5_nhwc_depthwise_1"} : (memref<4014080xf32>, memref<288xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @unpack_pairs_nhwc(%ws_dw_nhwc_even_2007040_s5, %ws_dw_nhwc_odd_2007040_s5, %s320, %c4014080) {kcert.stage = "s5_nhwc_depthwise_2"} : (memref<2007040xf32>, memref<2007040xf32>, memref<4014080xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s320, %ws_bn_16384_a_s6, %ws_bn_16384_b_s6, %c512) {kcert.stage = "s6_nhwc_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s320, %ws_bn_16384_a_s6, %ws_bn_16384_b_s6, %s323, %s324, %ws_bn_32_var_s6, %s161, %s162, %c32) {kcert.stage = "s6_nhwc_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_0(%s320, %s323, %s324, %s4, %s5, %s322, %c4014080) {kcert.stage = "s7_nhwc_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_krsc(%s6, %ws_conv_nhwc_krsc_2048_s9, %c2048) {kcert.stage = "s9_nhwc_conv_0"} : (memref<512xf32>, memref<2048xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%s322, %ws_conv_nhwc_krsc_2048_s9, %ws_conv_nhwc_part_8028160_s9, %c125440, %c64, %c32) {kcert.stage = "s9_nhwc_conv_1"} : (memref<4014080xf32>, memref<2048xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_8028160_s9, %s325, %c2007040) {kcert.stage = "s9_nhwc_conv_2"} : (memref<8028160xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s325, %ws_bn_8192_a_s10, %ws_bn_8192_b_s10, %c512) {kcert.stage = "s10_nhwc_bn_stats_0"} : (memref<2007040xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s325, %ws_bn_8192_a_s10, %ws_bn_8192_b_s10, %s328, %s329, %ws_bn_16_var_s10, %s164, %s165, %c16) {kcert.stage = "s10_nhwc_bn_stats_1"} : (memref<2007040xf32>, memref<8192xf32>, memref<8192xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @bn_apply_1(%s325, %s328, %s329, %s7, %s8, %s327, %c2007040) {kcert.stage = "s11_nhwc_bn_apply"} : (memref<2007040xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%s327, %s9, %s330, %c125440, %c96, %c16) {kcert.stage = "s12_nhwc_conv"} : (memref<2007040xf32>, memref<1536xf32>, memref<12042240xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s330, %ws_bn_24576_a_s13, %ws_bn_24576_b_s13, %c256) {kcert.stage = "s13_nhwc_bn_stats_0"} : (memref<12042240xf32>, memref<24576xf32>, memref<24576xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s330, %ws_bn_24576_a_s13, %ws_bn_24576_b_s13, %s333, %s334, %ws_bn_96_var_s13, %s167, %s168, %c96) {kcert.stage = "s13_nhwc_bn_stats_1"} : (memref<12042240xf32>, memref<24576xf32>, memref<24576xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_2(%s330, %s333, %s334, %s10, %s11, %s332, %c12042240) {kcert.stage = "s14_nhwc_bn_apply"} : (memref<12042240xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<12042240xf32>, index) -> ()
    func.call @depthwise_pair_0(%s332, %s12, %ws_dw_nhwc_even_1505280_s16, %ws_dw_nhwc_odd_1505280_s16, %c1505280) {kcert.stage = "s16_nhwc_depthwise_0"} : (memref<12042240xf32>, memref<864xf32>, memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_0(%ws_dw_nhwc_even_1505280_s16, %ws_dw_nhwc_odd_1505280_s16, %s335, %c3010560) {kcert.stage = "s16_nhwc_depthwise_1"} : (memref<1505280xf32>, memref<1505280xf32>, memref<3010560xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s335, %ws_bn_21504_a_s17, %ws_bn_21504_b_s17, %c224) {kcert.stage = "s17_nhwc_bn_stats_0"} : (memref<3010560xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s335, %ws_bn_21504_a_s17, %ws_bn_21504_b_s17, %s338, %s339, %ws_bn_96_var_s17, %s170, %s171, %c96) {kcert.stage = "s17_nhwc_bn_stats_1"} : (memref<3010560xf32>, memref<21504xf32>, memref<21504xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_3(%s335, %s338, %s339, %s13, %s14, %s337, %c3010560) {kcert.stage = "s18_nhwc_bn_apply"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<3010560xf32>, index) -> ()
    func.call @conv_krsc_0(%s15, %ws_conv_nhwc_krsc_6144_s20, %c6144) {kcert.stage = "s20_nhwc_conv_0"} : (memref<2304xf32>, memref<6144xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%s337, %ws_conv_nhwc_krsc_6144_s20, %ws_conv_nhwc_part_2007040_s20, %c31360, %c64, %c96) {kcert.stage = "s20_nhwc_conv_1"} : (memref<3010560xf32>, memref<6144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2007040_s20, %s340, %c752640) {kcert.stage = "s20_nhwc_conv_2"} : (memref<2007040xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s340, %ws_bn_5376_a_s21, %ws_bn_5376_b_s21, %c224) {kcert.stage = "s21_nhwc_bn_stats_0"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s340, %ws_bn_5376_a_s21, %ws_bn_5376_b_s21, %s343, %s344, %ws_bn_24_var_s21, %c24) {kcert.stage = "s21_nhwc_bn_stats_1"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_update(%s173, %s174, %s343, %ws_bn_24_var_s21, %c24) {kcert.stage = "s21_nhwc_bn_stats_2"} : (memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply_4(%s340, %s343, %s344, %s16, %s17, %s342, %c752640) {kcert.stage = "s22_nhwc_bn_apply"} : (memref<752640xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_nhwc_gemm_2(%s342, %s18, %s345, %c31360, %c144, %c24) {kcert.stage = "s23_nhwc_conv"} : (memref<752640xf32>, memref<3456xf32>, memref<4515840xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_5(%s345, %ws_bn_32256_a_s24, %ws_bn_32256_b_s24, %c224) {kcert.stage = "s24_nhwc_bn_stats_0"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s345, %ws_bn_32256_a_s24, %ws_bn_32256_b_s24, %s348, %s349, %ws_bn_144_var_s24, %c144) {kcert.stage = "s24_nhwc_bn_stats_1"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_update_0(%s176, %s177, %s348, %ws_bn_144_var_s24, %c144) {kcert.stage = "s24_nhwc_bn_stats_2"} : (memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_5(%s345, %s348, %s349, %s19, %s20, %s347, %c4515840) {kcert.stage = "s25_nhwc_bn_apply"} : (memref<4515840xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<4515840xf32>, index) -> ()
    func.call @depthwise_pair_1(%s347, %s21, %ws_dw_nhwc_even_2257920_s27, %ws_dw_nhwc_odd_2257920_s27, %c2257920) {kcert.stage = "s27_nhwc_depthwise_0"} : (memref<4515840xf32>, memref<1296xf32>, memref<2257920xf32>, memref<2257920xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_1(%ws_dw_nhwc_even_2257920_s27, %ws_dw_nhwc_odd_2257920_s27, %s350, %c4515840) {kcert.stage = "s27_nhwc_depthwise_1"} : (memref<2257920xf32>, memref<2257920xf32>, memref<4515840xf32>, index) -> ()
    func.call @bn_partials_shifted_5(%s350, %ws_bn_32256_a_s28, %ws_bn_32256_b_s28, %c224) {kcert.stage = "s28_nhwc_bn_stats_0"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s350, %ws_bn_32256_a_s28, %ws_bn_32256_b_s28, %s353, %s354, %ws_bn_144_var_s28, %c144) {kcert.stage = "s28_nhwc_bn_stats_1"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_update_0(%s179, %s180, %s353, %ws_bn_144_var_s28, %c144) {kcert.stage = "s28_nhwc_bn_stats_2"} : (memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_5(%s350, %s353, %s354, %s22, %s23, %s352, %c4515840) {kcert.stage = "s29_nhwc_bn_apply"} : (memref<4515840xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<4515840xf32>, index) -> ()
    func.call @conv_krsc_1(%s24, %ws_conv_nhwc_krsc_9216_s31, %c9216) {kcert.stage = "s31_nhwc_conv_0"} : (memref<3456xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%s352, %ws_conv_nhwc_krsc_9216_s31, %ws_conv_nhwc_part_2007040_s31, %c31360, %c64, %c144) {kcert.stage = "s31_nhwc_conv_1"} : (memref<4515840xf32>, memref<9216xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2007040_s31, %s355, %c752640) {kcert.stage = "s31_nhwc_conv_2"} : (memref<2007040xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s355, %ws_bn_5376_a_s32, %ws_bn_5376_b_s32, %c224) {kcert.stage = "s32_nhwc_bn_stats_0"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s355, %ws_bn_5376_a_s32, %ws_bn_5376_b_s32, %s358, %s359, %ws_bn_24_var_s32, %c24) {kcert.stage = "s32_nhwc_bn_stats_1"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_update(%s182, %s183, %s358, %ws_bn_24_var_s32, %c24) {kcert.stage = "s32_nhwc_bn_stats_2"} : (memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply_4(%s355, %s358, %s359, %s25, %s26, %s357, %c752640) {kcert.stage = "s33_nhwc_bn_apply"} : (memref<752640xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_nhwc_gemm_2(%s357, %s27, %s360, %c31360, %c144, %c24) {kcert.stage = "s34_nhwc_conv"} : (memref<752640xf32>, memref<3456xf32>, memref<4515840xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_5(%s360, %ws_bn_32256_a_s35, %ws_bn_32256_b_s35, %c224) {kcert.stage = "s35_nhwc_bn_stats_0"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s360, %ws_bn_32256_a_s35, %ws_bn_32256_b_s35, %s363, %s364, %ws_bn_144_var_s35, %c144) {kcert.stage = "s35_nhwc_bn_stats_1"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_update_0(%s185, %s186, %s363, %ws_bn_144_var_s35, %c144) {kcert.stage = "s35_nhwc_bn_stats_2"} : (memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_5(%s360, %s363, %s364, %s28, %s29, %s362, %c4515840) {kcert.stage = "s36_nhwc_bn_apply"} : (memref<4515840xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<4515840xf32>, index) -> ()
    func.call @depthwise_pair_2(%s362, %s30, %ws_dw_nhwc_even_564480_s38, %ws_dw_nhwc_odd_564480_s38, %c564480) {kcert.stage = "s38_nhwc_depthwise_0"} : (memref<4515840xf32>, memref<1296xf32>, memref<564480xf32>, memref<564480xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_2(%ws_dw_nhwc_even_564480_s38, %ws_dw_nhwc_odd_564480_s38, %s365, %c1128960) {kcert.stage = "s38_nhwc_depthwise_1"} : (memref<564480xf32>, memref<564480xf32>, memref<1128960xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s365, %ws_bn_23040_a_s39, %ws_bn_23040_b_s39, %c160) {kcert.stage = "s39_nhwc_bn_stats_0"} : (memref<1128960xf32>, memref<23040xf32>, memref<23040xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s365, %ws_bn_23040_a_s39, %ws_bn_23040_b_s39, %s368, %s369, %ws_bn_144_var_s39, %s188, %s189, %c144) {kcert.stage = "s39_nhwc_bn_stats_1"} : (memref<1128960xf32>, memref<23040xf32>, memref<23040xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_6(%s365, %s368, %s369, %s31, %s32, %s367, %c1128960) {kcert.stage = "s40_nhwc_bn_apply"} : (memref<1128960xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_krsc_2(%s33, %ws_conv_nhwc_krsc_9216_s42, %c9216) {kcert.stage = "s42_nhwc_conv_0"} : (memref<4608xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_nhwc_gemm_4(%s367, %ws_conv_nhwc_krsc_9216_s42, %ws_conv_nhwc_part_501760_s42, %c7840, %c64, %c144) {kcert.stage = "s42_nhwc_conv_1"} : (memref<1128960xf32>, memref<9216xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_501760_s42, %s370, %c250880) {kcert.stage = "s42_nhwc_conv_2"} : (memref<501760xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s370, %ws_bn_5120_a_s43, %ws_bn_5120_b_s43, %c160) {kcert.stage = "s43_nhwc_bn_stats_0"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s370, %ws_bn_5120_a_s43, %ws_bn_5120_b_s43, %s373, %s374, %ws_bn_32_var_s43, %s191, %s192, %c32) {kcert.stage = "s43_nhwc_bn_stats_1"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_7(%s370, %s373, %s374, %s34, %s35, %s372, %c250880) {kcert.stage = "s44_nhwc_bn_apply"} : (memref<250880xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s372, %s36, %s375, %c7840, %c192, %c32) {kcert.stage = "s45_nhwc_conv"} : (memref<250880xf32>, memref<6144xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s375, %ws_bn_30720_a_s46, %ws_bn_30720_b_s46, %c160) {kcert.stage = "s46_nhwc_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s375, %ws_bn_30720_a_s46, %ws_bn_30720_b_s46, %s378, %s379, %ws_bn_192_var_s46, %s194, %s195, %c192) {kcert.stage = "s46_nhwc_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_8(%s375, %s378, %s379, %s37, %s38, %s377, %c1505280) {kcert.stage = "s47_nhwc_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @depthwise_pair_3(%s377, %s39, %ws_dw_nhwc_even_752640_s49, %ws_dw_nhwc_odd_752640_s49, %c752640) {kcert.stage = "s49_nhwc_depthwise_0"} : (memref<1505280xf32>, memref<1728xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_3(%ws_dw_nhwc_even_752640_s49, %ws_dw_nhwc_odd_752640_s49, %s380, %c1505280) {kcert.stage = "s49_nhwc_depthwise_1"} : (memref<752640xf32>, memref<752640xf32>, memref<1505280xf32>, index) -> ()
    func.call @bn_partials_shifted_8(%s380, %ws_bn_30720_a_s50, %ws_bn_30720_b_s50, %c160) {kcert.stage = "s50_nhwc_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s380, %ws_bn_30720_a_s50, %ws_bn_30720_b_s50, %s383, %s384, %ws_bn_192_var_s50, %s197, %s198, %c192) {kcert.stage = "s50_nhwc_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_8(%s380, %s383, %s384, %s40, %s41, %s382, %c1505280) {kcert.stage = "s51_nhwc_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv_krsc_3(%s42, %ws_conv_nhwc_krsc_12288_s53, %c12288) {kcert.stage = "s53_nhwc_conv_0"} : (memref<6144xf32>, memref<12288xf32>, index) -> ()
    func.call @conv_nhwc_gemm_6(%s382, %ws_conv_nhwc_krsc_12288_s53, %ws_conv_nhwc_part_501760_s53, %c7840, %c64, %c192) {kcert.stage = "s53_nhwc_conv_1"} : (memref<1505280xf32>, memref<12288xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_501760_s53, %s385, %c250880) {kcert.stage = "s53_nhwc_conv_2"} : (memref<501760xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s385, %ws_bn_5120_a_s54, %ws_bn_5120_b_s54, %c160) {kcert.stage = "s54_nhwc_bn_stats_0"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s385, %ws_bn_5120_a_s54, %ws_bn_5120_b_s54, %s388, %s389, %ws_bn_32_var_s54, %s200, %s201, %c32) {kcert.stage = "s54_nhwc_bn_stats_1"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_7(%s385, %s388, %s389, %s43, %s44, %s387, %c250880) {kcert.stage = "s55_nhwc_bn_apply"} : (memref<250880xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s387, %s45, %s390, %c7840, %c192, %c32) {kcert.stage = "s56_nhwc_conv"} : (memref<250880xf32>, memref<6144xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s390, %ws_bn_30720_a_s57, %ws_bn_30720_b_s57, %c160) {kcert.stage = "s57_nhwc_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s390, %ws_bn_30720_a_s57, %ws_bn_30720_b_s57, %s393, %s394, %ws_bn_192_var_s57, %s203, %s204, %c192) {kcert.stage = "s57_nhwc_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_8(%s390, %s393, %s394, %s46, %s47, %s392, %c1505280) {kcert.stage = "s58_nhwc_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @depthwise_pair_3(%s392, %s48, %ws_dw_nhwc_even_752640_s60, %ws_dw_nhwc_odd_752640_s60, %c752640) {kcert.stage = "s60_nhwc_depthwise_0"} : (memref<1505280xf32>, memref<1728xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_3(%ws_dw_nhwc_even_752640_s60, %ws_dw_nhwc_odd_752640_s60, %s395, %c1505280) {kcert.stage = "s60_nhwc_depthwise_1"} : (memref<752640xf32>, memref<752640xf32>, memref<1505280xf32>, index) -> ()
    func.call @bn_partials_shifted_8(%s395, %ws_bn_30720_a_s61, %ws_bn_30720_b_s61, %c160) {kcert.stage = "s61_nhwc_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s395, %ws_bn_30720_a_s61, %ws_bn_30720_b_s61, %s398, %s399, %ws_bn_192_var_s61, %s206, %s207, %c192) {kcert.stage = "s61_nhwc_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_8(%s395, %s398, %s399, %s49, %s50, %s397, %c1505280) {kcert.stage = "s62_nhwc_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv_krsc_3(%s51, %ws_conv_nhwc_krsc_12288_s64, %c12288) {kcert.stage = "s64_nhwc_conv_0"} : (memref<6144xf32>, memref<12288xf32>, index) -> ()
    func.call @conv_nhwc_gemm_6(%s397, %ws_conv_nhwc_krsc_12288_s64, %ws_conv_nhwc_part_501760_s64, %c7840, %c64, %c192) {kcert.stage = "s64_nhwc_conv_1"} : (memref<1505280xf32>, memref<12288xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_501760_s64, %s400, %c250880) {kcert.stage = "s64_nhwc_conv_2"} : (memref<501760xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s400, %ws_bn_5120_a_s65, %ws_bn_5120_b_s65, %c160) {kcert.stage = "s65_nhwc_bn_stats_0"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s400, %ws_bn_5120_a_s65, %ws_bn_5120_b_s65, %s403, %s404, %ws_bn_32_var_s65, %s209, %s210, %c32) {kcert.stage = "s65_nhwc_bn_stats_1"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_7(%s400, %s403, %s404, %s52, %s53, %s402, %c250880) {kcert.stage = "s66_nhwc_bn_apply"} : (memref<250880xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s402, %s54, %s405, %c7840, %c192, %c32) {kcert.stage = "s67_nhwc_conv"} : (memref<250880xf32>, memref<6144xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s405, %ws_bn_30720_a_s68, %ws_bn_30720_b_s68, %c160) {kcert.stage = "s68_nhwc_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s405, %ws_bn_30720_a_s68, %ws_bn_30720_b_s68, %s408, %s409, %ws_bn_192_var_s68, %s212, %s213, %c192) {kcert.stage = "s68_nhwc_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_8(%s405, %s408, %s409, %s55, %s56, %s407, %c1505280) {kcert.stage = "s69_nhwc_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @depthwise_pair_4(%s407, %s57, %ws_dw_nhwc_even_188160_s71, %ws_dw_nhwc_odd_188160_s71, %c188160) {kcert.stage = "s71_nhwc_depthwise_0"} : (memref<1505280xf32>, memref<1728xf32>, memref<188160xf32>, memref<188160xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_4(%ws_dw_nhwc_even_188160_s71, %ws_dw_nhwc_odd_188160_s71, %s410, %c376320) {kcert.stage = "s71_nhwc_depthwise_1"} : (memref<188160xf32>, memref<188160xf32>, memref<376320xf32>, index) -> ()
    func.call @bn_stats(%s410, %s413, %s414, %ws_bn_192_var_s72, %s215, %s216, %c192) {kcert.stage = "s72_nhwc_bn_stats_cta"} : (memref<376320xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_9(%s410, %s413, %s414, %s58, %s59, %s412, %c376320) {kcert.stage = "s73_nhwc_bn_apply"} : (memref<376320xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<376320xf32>, index) -> ()
    func.call @split_partials(%s412, %s60, %ws_conv_nhwc_part_376320_s75, %c5880, %c64, %c64) {kcert.stage = "s75_nhwc_conv_0"} : (memref<376320xf32>, memref<12288xf32>, memref<376320xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_part_376320_s75, %s415, %c125440) {kcert.stage = "s75_nhwc_conv_1"} : (memref<376320xf32>, memref<125440xf32>, index) -> ()
    func.call @bn_stats_0(%s415, %s418, %s419, %ws_bn_64_var_s76, %s218, %s219, %c64) {kcert.stage = "s76_nhwc_bn_stats_cta"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_10(%s415, %s418, %s419, %s61, %s62, %s417, %c125440) {kcert.stage = "s77_nhwc_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s417, %s63, %s420, %c1960, %c384, %c64) {kcert.stage = "s78_nhwc_conv"} : (memref<125440xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_stats_1(%s420, %s423, %s424, %ws_bn_384_var_s79, %s221, %s222, %c384) {kcert.stage = "s79_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s420, %s423, %s424, %s64, %s65, %s422, %c752640) {kcert.stage = "s80_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @depthwise_pair_5(%s422, %s66, %ws_dw_nhwc_even_376320_s82, %ws_dw_nhwc_odd_376320_s82, %c376320) {kcert.stage = "s82_nhwc_depthwise_0"} : (memref<752640xf32>, memref<3456xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_5(%ws_dw_nhwc_even_376320_s82, %ws_dw_nhwc_odd_376320_s82, %s425, %c752640) {kcert.stage = "s82_nhwc_depthwise_1"} : (memref<376320xf32>, memref<376320xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_stats_1(%s425, %s428, %s429, %ws_bn_384_var_s83, %s224, %s225, %c384) {kcert.stage = "s83_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s425, %s428, %s429, %s67, %s68, %s427, %c752640) {kcert.stage = "s84_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_0(%s427, %s69, %ws_conv_nhwc_part_752640_s86, %c11760, %c64, %c64) {kcert.stage = "s86_nhwc_conv_0"} : (memref<752640xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_752640_s86, %s430, %c125440) {kcert.stage = "s86_nhwc_conv_1"} : (memref<752640xf32>, memref<125440xf32>, index) -> ()
    func.call @bn_stats_0(%s430, %s433, %s434, %ws_bn_64_var_s87, %s227, %s228, %c64) {kcert.stage = "s87_nhwc_bn_stats_cta"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_10(%s430, %s433, %s434, %s70, %s71, %s432, %c125440) {kcert.stage = "s88_nhwc_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s432, %s72, %s435, %c1960, %c384, %c64) {kcert.stage = "s89_nhwc_conv"} : (memref<125440xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_stats_1(%s435, %s438, %s439, %ws_bn_384_var_s90, %s230, %s231, %c384) {kcert.stage = "s90_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s435, %s438, %s439, %s73, %s74, %s437, %c752640) {kcert.stage = "s91_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @depthwise_pair_5(%s437, %s75, %ws_dw_nhwc_even_376320_s93, %ws_dw_nhwc_odd_376320_s93, %c376320) {kcert.stage = "s93_nhwc_depthwise_0"} : (memref<752640xf32>, memref<3456xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_5(%ws_dw_nhwc_even_376320_s93, %ws_dw_nhwc_odd_376320_s93, %s440, %c752640) {kcert.stage = "s93_nhwc_depthwise_1"} : (memref<376320xf32>, memref<376320xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_stats_1(%s440, %s443, %s444, %ws_bn_384_var_s94, %s233, %s234, %c384) {kcert.stage = "s94_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s440, %s443, %s444, %s76, %s77, %s442, %c752640) {kcert.stage = "s95_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_0(%s442, %s78, %ws_conv_nhwc_part_752640_s97, %c11760, %c64, %c64) {kcert.stage = "s97_nhwc_conv_0"} : (memref<752640xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_752640_s97, %s445, %c125440) {kcert.stage = "s97_nhwc_conv_1"} : (memref<752640xf32>, memref<125440xf32>, index) -> ()
    func.call @bn_stats_0(%s445, %s448, %s449, %ws_bn_64_var_s98, %s236, %s237, %c64) {kcert.stage = "s98_nhwc_bn_stats_cta"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_10(%s445, %s448, %s449, %s79, %s80, %s447, %c125440) {kcert.stage = "s99_nhwc_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s447, %s81, %s450, %c1960, %c384, %c64) {kcert.stage = "s100_nhwc_conv"} : (memref<125440xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_stats_1(%s450, %s453, %s454, %ws_bn_384_var_s101, %s239, %s240, %c384) {kcert.stage = "s101_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s450, %s453, %s454, %s82, %s83, %s452, %c752640) {kcert.stage = "s102_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @depthwise_pair_5(%s452, %s84, %ws_dw_nhwc_even_376320_s104, %ws_dw_nhwc_odd_376320_s104, %c376320) {kcert.stage = "s104_nhwc_depthwise_0"} : (memref<752640xf32>, memref<3456xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_5(%ws_dw_nhwc_even_376320_s104, %ws_dw_nhwc_odd_376320_s104, %s455, %c752640) {kcert.stage = "s104_nhwc_depthwise_1"} : (memref<376320xf32>, memref<376320xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_stats_1(%s455, %s458, %s459, %ws_bn_384_var_s105, %s242, %s243, %c384) {kcert.stage = "s105_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s455, %s458, %s459, %s85, %s86, %s457, %c752640) {kcert.stage = "s106_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_0(%s457, %s87, %ws_conv_nhwc_part_752640_s108, %c11760, %c64, %c64) {kcert.stage = "s108_nhwc_conv_0"} : (memref<752640xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_752640_s108, %s460, %c125440) {kcert.stage = "s108_nhwc_conv_1"} : (memref<752640xf32>, memref<125440xf32>, index) -> ()
    func.call @bn_stats_0(%s460, %s463, %s464, %ws_bn_64_var_s109, %s245, %s246, %c64) {kcert.stage = "s109_nhwc_bn_stats_cta"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_10(%s460, %s463, %s464, %s88, %s89, %s462, %c125440) {kcert.stage = "s110_nhwc_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s462, %s90, %s465, %c1960, %c384, %c64) {kcert.stage = "s111_nhwc_conv"} : (memref<125440xf32>, memref<24576xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_stats_1(%s465, %s468, %s469, %ws_bn_384_var_s112, %s248, %s249, %c384) {kcert.stage = "s112_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s465, %s468, %s469, %s91, %s92, %s467, %c752640) {kcert.stage = "s113_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @depthwise_pair_5(%s467, %s93, %ws_dw_nhwc_even_376320_s115, %ws_dw_nhwc_odd_376320_s115, %c376320) {kcert.stage = "s115_nhwc_depthwise_0"} : (memref<752640xf32>, memref<3456xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_5(%ws_dw_nhwc_even_376320_s115, %ws_dw_nhwc_odd_376320_s115, %s470, %c752640) {kcert.stage = "s115_nhwc_depthwise_1"} : (memref<376320xf32>, memref<376320xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_stats_1(%s470, %s473, %s474, %ws_bn_384_var_s116, %s251, %s252, %c384) {kcert.stage = "s116_nhwc_bn_stats_cta"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_11(%s470, %s473, %s474, %s94, %s95, %s472, %c752640) {kcert.stage = "s117_nhwc_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_1(%s472, %s96, %ws_conv_nhwc_part_1128960_s119, %c11760, %c96, %c64) {kcert.stage = "s119_nhwc_conv_0"} : (memref<752640xf32>, memref<36864xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_part_1128960_s119, %s475, %c188160) {kcert.stage = "s119_nhwc_conv_1"} : (memref<1128960xf32>, memref<188160xf32>, index) -> ()
    func.call @bn_stats_2(%s475, %s478, %s479, %ws_bn_96_var_s120, %s254, %s255, %c96) {kcert.stage = "s120_nhwc_bn_stats_cta"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_12(%s475, %s478, %s479, %s97, %s98, %s477, %c188160) {kcert.stage = "s121_nhwc_bn_apply"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_8(%s477, %s99, %s480, %c1960, %c576, %c96) {kcert.stage = "s122_nhwc_conv"} : (memref<188160xf32>, memref<55296xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s480, %s483, %s484, %ws_bn_576_var_s123, %s257, %s258, %c576) {kcert.stage = "s123_nhwc_bn_stats_cta"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_13(%s480, %s483, %s484, %s100, %s101, %s482, %c1128960) {kcert.stage = "s124_nhwc_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @depthwise_pair_6(%s482, %s102, %ws_dw_nhwc_even_564480_s126, %ws_dw_nhwc_odd_564480_s126, %c564480) {kcert.stage = "s126_nhwc_depthwise_0"} : (memref<1128960xf32>, memref<5184xf32>, memref<564480xf32>, memref<564480xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_6(%ws_dw_nhwc_even_564480_s126, %ws_dw_nhwc_odd_564480_s126, %s485, %c1128960) {kcert.stage = "s126_nhwc_depthwise_1"} : (memref<564480xf32>, memref<564480xf32>, memref<1128960xf32>, index) -> ()
    func.call @bn_stats_3(%s485, %s488, %s489, %ws_bn_576_var_s127, %s260, %s261, %c576) {kcert.stage = "s127_nhwc_bn_stats_cta"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_13(%s485, %s488, %s489, %s103, %s104, %s487, %c1128960) {kcert.stage = "s128_nhwc_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @split_partials_2(%s487, %s105, %ws_conv_nhwc_part_1128960_s130, %c11760, %c96, %c96) {kcert.stage = "s130_nhwc_conv_0"} : (memref<1128960xf32>, memref<55296xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_part_1128960_s130, %s490, %c188160) {kcert.stage = "s130_nhwc_conv_1"} : (memref<1128960xf32>, memref<188160xf32>, index) -> ()
    func.call @bn_stats_2(%s490, %s493, %s494, %ws_bn_96_var_s131, %s263, %s264, %c96) {kcert.stage = "s131_nhwc_bn_stats_cta"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_12(%s490, %s493, %s494, %s106, %s107, %s492, %c188160) {kcert.stage = "s132_nhwc_bn_apply"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_8(%s492, %s108, %s495, %c1960, %c576, %c96) {kcert.stage = "s133_nhwc_conv"} : (memref<188160xf32>, memref<55296xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s495, %s498, %s499, %ws_bn_576_var_s134, %s266, %s267, %c576) {kcert.stage = "s134_nhwc_bn_stats_cta"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_13(%s495, %s498, %s499, %s109, %s110, %s497, %c1128960) {kcert.stage = "s135_nhwc_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @depthwise_pair_6(%s497, %s111, %ws_dw_nhwc_even_564480_s137, %ws_dw_nhwc_odd_564480_s137, %c564480) {kcert.stage = "s137_nhwc_depthwise_0"} : (memref<1128960xf32>, memref<5184xf32>, memref<564480xf32>, memref<564480xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_6(%ws_dw_nhwc_even_564480_s137, %ws_dw_nhwc_odd_564480_s137, %s500, %c1128960) {kcert.stage = "s137_nhwc_depthwise_1"} : (memref<564480xf32>, memref<564480xf32>, memref<1128960xf32>, index) -> ()
    func.call @bn_stats_3(%s500, %s503, %s504, %ws_bn_576_var_s138, %s269, %s270, %c576) {kcert.stage = "s138_nhwc_bn_stats_cta"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_13(%s500, %s503, %s504, %s112, %s113, %s502, %c1128960) {kcert.stage = "s139_nhwc_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @split_partials_2(%s502, %s114, %ws_conv_nhwc_part_1128960_s141, %c11760, %c96, %c96) {kcert.stage = "s141_nhwc_conv_0"} : (memref<1128960xf32>, memref<55296xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_part_1128960_s141, %s505, %c188160) {kcert.stage = "s141_nhwc_conv_1"} : (memref<1128960xf32>, memref<188160xf32>, index) -> ()
    func.call @bn_stats_2(%s505, %s508, %s509, %ws_bn_96_var_s142, %s272, %s273, %c96) {kcert.stage = "s142_nhwc_bn_stats_cta"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_12(%s505, %s508, %s509, %s115, %s116, %s507, %c188160) {kcert.stage = "s143_nhwc_bn_apply"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_8(%s507, %s117, %s510, %c1960, %c576, %c96) {kcert.stage = "s144_nhwc_conv"} : (memref<188160xf32>, memref<55296xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s510, %s513, %s514, %ws_bn_576_var_s145, %s275, %s276, %c576) {kcert.stage = "s145_nhwc_bn_stats_cta"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_13(%s510, %s513, %s514, %s118, %s119, %s512, %c1128960) {kcert.stage = "s146_nhwc_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @depthwise_pair_7(%s512, %s120, %ws_dw_nhwc_even_161280_s148, %ws_dw_nhwc_odd_161280_s148, %c161280) {kcert.stage = "s148_nhwc_depthwise_0"} : (memref<1128960xf32>, memref<5184xf32>, memref<161280xf32>, memref<161280xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_7(%ws_dw_nhwc_even_161280_s148, %ws_dw_nhwc_odd_161280_s148, %s515, %c282240) {kcert.stage = "s148_nhwc_depthwise_1"} : (memref<161280xf32>, memref<161280xf32>, memref<282240xf32>, index) -> ()
    func.call @bn_stats_4(%s515, %s518, %s519, %ws_bn_576_var_s149, %s278, %s279, %c576) {kcert.stage = "s149_nhwc_bn_stats_cta"} : (memref<282240xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_14(%s515, %s518, %s519, %s121, %s122, %s517, %c282240) {kcert.stage = "s150_nhwc_bn_apply"} : (memref<282240xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<282240xf32>, index) -> ()
    func.call @split_partials_3(%s517, %s123, %ws_conv_nhwc_part_470400_s152, %c2940, %c160, %c96) {kcert.stage = "s152_nhwc_conv_0"} : (memref<282240xf32>, memref<92160xf32>, memref<470400xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_470400_s152, %s520, %c78400) {kcert.stage = "s152_nhwc_conv_1"} : (memref<470400xf32>, memref<78400xf32>, index) -> ()
    func.call @bn_stats_5(%s520, %s523, %s524, %ws_bn_160_var_s153, %s281, %s282, %c160) {kcert.stage = "s153_nhwc_bn_stats_cta"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_15(%s520, %s523, %s524, %s124, %s125, %s522, %c78400) {kcert.stage = "s154_nhwc_bn_apply"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @split_partials_4(%s522, %s126, %ws_conv_nhwc_part_940800_s155, %c980, %c960, %c80) {kcert.stage = "s155_nhwc_conv_0"} : (memref<78400xf32>, memref<153600xf32>, memref<940800xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_6(%ws_conv_nhwc_part_940800_s155, %s525, %c470400) {kcert.stage = "s155_nhwc_conv_1"} : (memref<940800xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_stats_6(%s525, %s528, %s529, %ws_bn_960_var_s156, %s284, %s285, %c960) {kcert.stage = "s156_nhwc_bn_stats_cta"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_16(%s525, %s528, %s529, %s127, %s128, %s527, %c470400) {kcert.stage = "s157_nhwc_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @depthwise_pair_8(%s527, %s129, %ws_dw_nhwc_even_268800_s159, %ws_dw_nhwc_odd_268800_s159, %c268800) {kcert.stage = "s159_nhwc_depthwise_0"} : (memref<470400xf32>, memref<8640xf32>, memref<268800xf32>, memref<268800xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_8(%ws_dw_nhwc_even_268800_s159, %ws_dw_nhwc_odd_268800_s159, %s530, %c470400) {kcert.stage = "s159_nhwc_depthwise_1"} : (memref<268800xf32>, memref<268800xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_stats_6(%s530, %s533, %s534, %ws_bn_960_var_s160, %s287, %s288, %c960) {kcert.stage = "s160_nhwc_bn_stats_cta"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_16(%s530, %s533, %s534, %s130, %s131, %s532, %c470400) {kcert.stage = "s161_nhwc_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @split_partials_5(%s532, %s132, %ws_conv_nhwc_part_470400_s163, %c2940, %c160, %c160) {kcert.stage = "s163_nhwc_conv_0"} : (memref<470400xf32>, memref<153600xf32>, memref<470400xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_470400_s163, %s535, %c78400) {kcert.stage = "s163_nhwc_conv_1"} : (memref<470400xf32>, memref<78400xf32>, index) -> ()
    func.call @bn_stats_5(%s535, %s538, %s539, %ws_bn_160_var_s164, %s290, %s291, %c160) {kcert.stage = "s164_nhwc_bn_stats_cta"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_15(%s535, %s538, %s539, %s133, %s134, %s537, %c78400) {kcert.stage = "s165_nhwc_bn_apply"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @split_partials_4(%s537, %s135, %ws_conv_nhwc_part_940800_s166, %c980, %c960, %c80) {kcert.stage = "s166_nhwc_conv_0"} : (memref<78400xf32>, memref<153600xf32>, memref<940800xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_6(%ws_conv_nhwc_part_940800_s166, %s540, %c470400) {kcert.stage = "s166_nhwc_conv_1"} : (memref<940800xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_stats_6(%s540, %s543, %s544, %ws_bn_960_var_s167, %s293, %s294, %c960) {kcert.stage = "s167_nhwc_bn_stats_cta"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_16(%s540, %s543, %s544, %s136, %s137, %s542, %c470400) {kcert.stage = "s168_nhwc_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @depthwise_pair_8(%s542, %s138, %ws_dw_nhwc_even_268800_s170, %ws_dw_nhwc_odd_268800_s170, %c268800) {kcert.stage = "s170_nhwc_depthwise_0"} : (memref<470400xf32>, memref<8640xf32>, memref<268800xf32>, memref<268800xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_8(%ws_dw_nhwc_even_268800_s170, %ws_dw_nhwc_odd_268800_s170, %s545, %c470400) {kcert.stage = "s170_nhwc_depthwise_1"} : (memref<268800xf32>, memref<268800xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_stats_6(%s545, %s548, %s549, %ws_bn_960_var_s171, %s296, %s297, %c960) {kcert.stage = "s171_nhwc_bn_stats_cta"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_16(%s545, %s548, %s549, %s139, %s140, %s547, %c470400) {kcert.stage = "s172_nhwc_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @split_partials_5(%s547, %s141, %ws_conv_nhwc_part_470400_s174, %c2940, %c160, %c160) {kcert.stage = "s174_nhwc_conv_0"} : (memref<470400xf32>, memref<153600xf32>, memref<470400xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_470400_s174, %s550, %c78400) {kcert.stage = "s174_nhwc_conv_1"} : (memref<470400xf32>, memref<78400xf32>, index) -> ()
    func.call @bn_stats_5(%s550, %s553, %s554, %ws_bn_160_var_s175, %s299, %s300, %c160) {kcert.stage = "s175_nhwc_bn_stats_cta"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_15(%s550, %s553, %s554, %s142, %s143, %s552, %c78400) {kcert.stage = "s176_nhwc_bn_apply"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @split_partials_4(%s552, %s144, %ws_conv_nhwc_part_940800_s177, %c980, %c960, %c80) {kcert.stage = "s177_nhwc_conv_0"} : (memref<78400xf32>, memref<153600xf32>, memref<940800xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_6(%ws_conv_nhwc_part_940800_s177, %s555, %c470400) {kcert.stage = "s177_nhwc_conv_1"} : (memref<940800xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_stats_6(%s555, %s558, %s559, %ws_bn_960_var_s178, %s302, %s303, %c960) {kcert.stage = "s178_nhwc_bn_stats_cta"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_16(%s555, %s558, %s559, %s145, %s146, %s557, %c470400) {kcert.stage = "s179_nhwc_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @depthwise_pair_8(%s557, %s147, %ws_dw_nhwc_even_268800_s181, %ws_dw_nhwc_odd_268800_s181, %c268800) {kcert.stage = "s181_nhwc_depthwise_0"} : (memref<470400xf32>, memref<8640xf32>, memref<268800xf32>, memref<268800xf32>, index) -> ()
    func.call @unpack_pairs_nhwc_8(%ws_dw_nhwc_even_268800_s181, %ws_dw_nhwc_odd_268800_s181, %s560, %c470400) {kcert.stage = "s181_nhwc_depthwise_1"} : (memref<268800xf32>, memref<268800xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_stats_6(%s560, %s563, %s564, %ws_bn_960_var_s182, %s305, %s306, %c960) {kcert.stage = "s182_nhwc_bn_stats_cta"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_16(%s560, %s563, %s564, %s148, %s149, %s562, %c470400) {kcert.stage = "s183_nhwc_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @split_partials_6(%s562, %s150, %ws_conv_nhwc_part_940800_s185, %c2940, %c320, %c160) {kcert.stage = "s185_nhwc_conv_0"} : (memref<470400xf32>, memref<307200xf32>, memref<940800xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_7(%ws_conv_nhwc_part_940800_s185, %s565, %c156800) {kcert.stage = "s185_nhwc_conv_1"} : (memref<940800xf32>, memref<156800xf32>, index) -> ()
    func.call @bn_stats_7(%s565, %s568, %s569, %ws_bn_320_var_s186, %s308, %s309, %c320) {kcert.stage = "s186_nhwc_bn_stats_cta"} : (memref<156800xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, index) -> ()
    func.call @bn_apply_17(%s565, %s568, %s569, %s151, %s152, %s567, %c156800) {kcert.stage = "s187_nhwc_bn_apply"} : (memref<156800xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<156800xf32>, index) -> ()
    func.call @split_partials_7(%s567, %s153, %ws_conv_nhwc_part_1254400_s188, %c980, %c1280, %c160) {kcert.stage = "s188_nhwc_conv_0"} : (memref<156800xf32>, memref<409600xf32>, memref<1254400xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_8(%ws_conv_nhwc_part_1254400_s188, %s570, %c627200) {kcert.stage = "s188_nhwc_conv_1"} : (memref<1254400xf32>, memref<627200xf32>, index) -> ()
    func.call @bn_stats_8(%s570, %s573, %s574, %ws_bn_1280_var_s189, %s311, %s312, %c1280) {kcert.stage = "s189_nhwc_bn_stats_cta"} : (memref<627200xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, index) -> ()
    func.call @bn_apply_18(%s570, %s573, %s574, %s154, %s155, %s572, %c627200) {kcert.stage = "s190_nhwc_bn_apply"} : (memref<627200xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<627200xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s572, %ws_nchw_s572_v2, %c627200) {kcert.stage = "s192_archived_pool_0"} : (memref<627200xf32>, memref<627200xf32>, index) -> ()
    func.call @pool(%ws_nchw_s572_v2, %s575, %c10) {kcert.stage = "s192_archived_pool_1"} : (memref<627200xf32>, memref<12800xf32>, index) -> ()
    func.call @gemm_warp(%s575, %s156, %s157, %s576, %c10) {kcert.stage = "s193_archived_gemm_warp"} : (memref<12800xf32>, memref<1280000xf32>, memref<1000xf32>, memref<10000xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<1505280xf32>, %weight: memref<864xf32>, %output: memref<4014080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 27 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 224 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 224 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 223 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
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
        memref.store %sum, %output[%out_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %buf18: memref<1xi64>, %buf19: memref<1xi64>, %buf20: memref<1xi64>, %buf21: memref<1xi64>, %buf22: memref<1xi64>, %buf23: memref<1xi64>, %buf24: memref<1xi64>, %buf25: memref<1xi64>, %buf26: memref<1xi64>, %buf27: memref<1xi64>, %buf28: memref<1xi64>, %buf29: memref<1xi64>, %buf30: memref<1xi64>, %buf31: memref<1xi64>, %buf32: memref<1xi64>, %buf33: memref<1xi64>, %buf34: memref<1xi64>, %buf35: memref<1xi64>, %buf36: memref<1xi64>, %buf37: memref<1xi64>, %buf38: memref<1xi64>, %buf39: memref<1xi64>, %buf40: memref<1xi64>, %buf41: memref<1xi64>, %buf42: memref<1xi64>, %buf43: memref<1xi64>, %buf44: memref<1xi64>, %buf45: memref<1xi64>, %buf46: memref<1xi64>, %buf47: memref<1xi64>, %buf48: memref<1xi64>, %buf49: memref<1xi64>, %buf50: memref<1xi64>, %buf51: memref<1xi64>, %count: index) {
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
    %scalar27 = arith.constant 1 : i64
    %scalar28 = arith.constant 1 : i64
    %scalar29 = arith.constant 1 : i64
    %scalar30 = arith.constant 1 : i64
    %scalar31 = arith.constant 1 : i64
    %scalar32 = arith.constant 1 : i64
    %scalar33 = arith.constant 1 : i64
    %scalar34 = arith.constant 1 : i64
    %scalar35 = arith.constant 1 : i64
    %scalar36 = arith.constant 1 : i64
    %scalar37 = arith.constant 1 : i64
    %scalar38 = arith.constant 1 : i64
    %scalar39 = arith.constant 1 : i64
    %scalar40 = arith.constant 1 : i64
    %scalar41 = arith.constant 1 : i64
    %scalar42 = arith.constant 1 : i64
    %scalar43 = arith.constant 1 : i64
    %scalar44 = arith.constant 1 : i64
    %scalar45 = arith.constant 1 : i64
    %scalar46 = arith.constant 1 : i64
    %scalar47 = arith.constant 1 : i64
    %scalar48 = arith.constant 1 : i64
    %scalar49 = arith.constant 1 : i64
    %scalar50 = arith.constant 1 : i64
    %scalar51 = arith.constant 1 : i64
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
      %x27 = memref.load %buf27[%i] : memref<1xi64>
      %r27 = arith.addi %x27, %scalar27 : i64
      memref.store %r27, %buf27[%i] : memref<1xi64>
      %x28 = memref.load %buf28[%i] : memref<1xi64>
      %r28 = arith.addi %x28, %scalar28 : i64
      memref.store %r28, %buf28[%i] : memref<1xi64>
      %x29 = memref.load %buf29[%i] : memref<1xi64>
      %r29 = arith.addi %x29, %scalar29 : i64
      memref.store %r29, %buf29[%i] : memref<1xi64>
      %x30 = memref.load %buf30[%i] : memref<1xi64>
      %r30 = arith.addi %x30, %scalar30 : i64
      memref.store %r30, %buf30[%i] : memref<1xi64>
      %x31 = memref.load %buf31[%i] : memref<1xi64>
      %r31 = arith.addi %x31, %scalar31 : i64
      memref.store %r31, %buf31[%i] : memref<1xi64>
      %x32 = memref.load %buf32[%i] : memref<1xi64>
      %r32 = arith.addi %x32, %scalar32 : i64
      memref.store %r32, %buf32[%i] : memref<1xi64>
      %x33 = memref.load %buf33[%i] : memref<1xi64>
      %r33 = arith.addi %x33, %scalar33 : i64
      memref.store %r33, %buf33[%i] : memref<1xi64>
      %x34 = memref.load %buf34[%i] : memref<1xi64>
      %r34 = arith.addi %x34, %scalar34 : i64
      memref.store %r34, %buf34[%i] : memref<1xi64>
      %x35 = memref.load %buf35[%i] : memref<1xi64>
      %r35 = arith.addi %x35, %scalar35 : i64
      memref.store %r35, %buf35[%i] : memref<1xi64>
      %x36 = memref.load %buf36[%i] : memref<1xi64>
      %r36 = arith.addi %x36, %scalar36 : i64
      memref.store %r36, %buf36[%i] : memref<1xi64>
      %x37 = memref.load %buf37[%i] : memref<1xi64>
      %r37 = arith.addi %x37, %scalar37 : i64
      memref.store %r37, %buf37[%i] : memref<1xi64>
      %x38 = memref.load %buf38[%i] : memref<1xi64>
      %r38 = arith.addi %x38, %scalar38 : i64
      memref.store %r38, %buf38[%i] : memref<1xi64>
      %x39 = memref.load %buf39[%i] : memref<1xi64>
      %r39 = arith.addi %x39, %scalar39 : i64
      memref.store %r39, %buf39[%i] : memref<1xi64>
      %x40 = memref.load %buf40[%i] : memref<1xi64>
      %r40 = arith.addi %x40, %scalar40 : i64
      memref.store %r40, %buf40[%i] : memref<1xi64>
      %x41 = memref.load %buf41[%i] : memref<1xi64>
      %r41 = arith.addi %x41, %scalar41 : i64
      memref.store %r41, %buf41[%i] : memref<1xi64>
      %x42 = memref.load %buf42[%i] : memref<1xi64>
      %r42 = arith.addi %x42, %scalar42 : i64
      memref.store %r42, %buf42[%i] : memref<1xi64>
      %x43 = memref.load %buf43[%i] : memref<1xi64>
      %r43 = arith.addi %x43, %scalar43 : i64
      memref.store %r43, %buf43[%i] : memref<1xi64>
      %x44 = memref.load %buf44[%i] : memref<1xi64>
      %r44 = arith.addi %x44, %scalar44 : i64
      memref.store %r44, %buf44[%i] : memref<1xi64>
      %x45 = memref.load %buf45[%i] : memref<1xi64>
      %r45 = arith.addi %x45, %scalar45 : i64
      memref.store %r45, %buf45[%i] : memref<1xi64>
      %x46 = memref.load %buf46[%i] : memref<1xi64>
      %r46 = arith.addi %x46, %scalar46 : i64
      memref.store %r46, %buf46[%i] : memref<1xi64>
      %x47 = memref.load %buf47[%i] : memref<1xi64>
      %r47 = arith.addi %x47, %scalar47 : i64
      memref.store %r47, %buf47[%i] : memref<1xi64>
      %x48 = memref.load %buf48[%i] : memref<1xi64>
      %r48 = arith.addi %x48, %scalar48 : i64
      memref.store %r48, %buf48[%i] : memref<1xi64>
      %x49 = memref.load %buf49[%i] : memref<1xi64>
      %r49 = arith.addi %x49, %scalar49 : i64
      memref.store %r49, %buf49[%i] : memref<1xi64>
      %x50 = memref.load %buf50[%i] : memref<1xi64>
      %r50 = arith.addi %x50, %scalar50 : i64
      memref.store %r50, %buf50[%i] : memref<1xi64>
      %x51 = memref.load %buf51[%i] : memref<1xi64>
      %r51 = arith.addi %x51, %scalar51 : i64
      memref.store %r51, %buf51[%i] : memref<1xi64>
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
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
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
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<4014080xf32>, %nhwc: memref<4014080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 12544 : index
    %bstride = arith.constant 401408 : index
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
          %x = memref.load %input[%addr] : memref<4014080xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depthwise_pair(%input: memref<4014080xf32>, %weight: memref<288xf32>, %even: memref<2007040xf32>, %odd: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c56 = arith.constant 56 : index
    %c112 = arith.constant 112 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c401408 = arith.constant 401408 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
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
      %pair = arith.remui %pixel, %c56 : index
      %row = arith.divui %pixel, %c56 : index
      %oy = arith.remui %row, %c112 : index
      %batch = arith.divui %row, %c112 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c401408 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c113 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c111 : index
      %x0 = arith.remui %x0shift, %c112 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c113 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c111 : index
      %x1 = arith.remui %x1shift, %c112 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c113 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c111 : index
      %x2 = arith.remui %x2shift, %c112 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c113 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c111 : index
      %x3 = arith.remui %x3shift, %c112 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c113 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c111 : index
      %y0 = arith.remui %y0shift, %c112 : index
      %row0 = arith.muli %y0, %c112 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c32 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<4014080xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c32 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<4014080xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c32 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<4014080xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c32 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<4014080xf32>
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
      %y1hi = arith.cmpi ult, %y1p, %c113 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c111 : index
      %y1 = arith.remui %y1shift, %c112 : index
      %row1 = arith.muli %y1, %c112 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c32 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<4014080xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c32 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<4014080xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c32 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<4014080xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c32 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<4014080xf32>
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
      %y2hi = arith.cmpi ult, %y2p, %c113 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c111 : index
      %y2 = arith.remui %y2shift, %c112 : index
      %row2 = arith.muli %y2, %c112 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c32 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<4014080xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c32 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<4014080xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c32 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<4014080xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c32 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<4014080xf32>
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
      memref.store %sum0_8, %even[%i] : memref<2007040xf32>
      memref.store %sum1_8, %odd[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc(%even: memref<2007040xf32>, %odd: memref<2007040xf32>, %out: memref<4014080xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c112 = arith.constant 112 : index
    %c56 = arith.constant 56 : index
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
      %x = arith.remui %pix, %c112 : index
      %row = arith.divui %pix, %c112 : index
      %rowbase = arith.muli %row, %c56 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c32 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<2007040xf32>
      %b = memref.load %odd[%addr] : memref<2007040xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 401408 : index
    %channels = arith.constant 32 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<4014080xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<4014080xf32>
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

  func.func @bn_reduce_shifted_0(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %running_mean: memref<32xf32>, %running_var: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 512 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 32 : index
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
        %shift = memref.load %x[%channel] : memref<4014080xf32>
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

  func.func @bn_apply_0(%x: memref<4014080xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 32 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<4014080xf32>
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
      memref.store %tail0, %y[%i] : memref<4014080xf32>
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

  func.func @conv_nhwc_gemm(%a: memref<4014080xf32>, %b: memref<2048xf32>, %c: memref<8028160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<4014080xf32>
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
        memref.store %dot, %c[%c_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<8028160xf32>, %out: memref<2007040xf32>, %count: index) {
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
      %v0 = memref.load %w[%src] : memref<8028160xf32>
      memref.store %v0, %out[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<2007040xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 200704 : index
    %channels = arith.constant 16 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<2007040xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<2007040xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<8192xf32>
        memref.store %t2, %partial2[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<2007040xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %variance: memref<16xf32>, %running_mean: memref<16xf32>, %running_var: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 512 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 16 : index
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
        %shift = memref.load %x[%channel] : memref<2007040xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_1(%x: memref<2007040xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %weight: memref<16xf32>, %bias: memref<16xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<2007040xf32>
      %mean = memref.load %save_mean[%channel] : memref<16xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<16xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<16xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<16xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_0(%a: memref<2007040xf32>, %b: memref<1536xf32>, %c: memref<12042240xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<2007040xf32>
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
        memref.store %dot, %c[%c_index] : memref<12042240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<12042240xf32>, %partial: memref<24576xf32>, %partial2: memref<24576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 1204224 : index
    %channels = arith.constant 96 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<12042240xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<12042240xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<24576xf32>
        memref.store %t2, %partial2[%out_index] : memref<24576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<12042240xf32>, %partial: memref<24576xf32>, %partial2: memref<24576xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 96 : index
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
        %shift = memref.load %x[%channel] : memref<12042240xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<24576xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<24576xf32>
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

  func.func @bn_apply_2(%x: memref<12042240xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<12042240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<12042240xf32>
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
      memref.store %tail0, %y[%i] : memref<12042240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @depthwise_pair_0(%input: memref<12042240xf32>, %weight: memref<864xf32>, %even: memref<1505280xf32>, %odd: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    %c28 = arith.constant 28 : index
    %c56 = arith.constant 56 : index
    %c2 = arith.constant 2 : index
    %c1204224 = arith.constant 1204224 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %c112 = arith.constant 112 : index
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
      %pair = arith.remui %pixel, %c28 : index
      %row = arith.divui %pixel, %c28 : index
      %oy = arith.remui %row, %c56 : index
      %batch = arith.divui %row, %c56 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c1204224 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c113 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c111 : index
      %x0 = arith.remui %x0shift, %c112 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c113 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c111 : index
      %x1 = arith.remui %x1shift, %c112 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c113 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c111 : index
      %x2 = arith.remui %x2shift, %c112 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c113 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c111 : index
      %x3 = arith.remui %x3shift, %c112 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c113 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c111 : index
      %x4 = arith.remui %x4shift, %c112 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c113 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c111 : index
      %y0 = arith.remui %y0shift, %c112 : index
      %row0 = arith.muli %y0, %c112 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c96 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<12042240xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c96 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<12042240xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c96 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<12042240xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c96 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<12042240xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c96 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<12042240xf32>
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
      %y1hi = arith.cmpi ult, %y1p, %c113 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c111 : index
      %y1 = arith.remui %y1shift, %c112 : index
      %row1 = arith.muli %y1, %c112 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c96 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<12042240xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c96 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<12042240xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c96 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<12042240xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c96 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<12042240xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c96 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<12042240xf32>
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
      %y2hi = arith.cmpi ult, %y2p, %c113 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c111 : index
      %y2 = arith.remui %y2shift, %c112 : index
      %row2 = arith.muli %y2, %c112 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c96 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<12042240xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c96 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<12042240xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c96 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<12042240xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c96 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<12042240xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c96 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<12042240xf32>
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
      memref.store %sum0_8, %even[%i] : memref<1505280xf32>
      memref.store %sum1_8, %odd[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_0(%even: memref<1505280xf32>, %odd: memref<1505280xf32>, %out: memref<3010560xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c56 = arith.constant 56 : index
    %c28 = arith.constant 28 : index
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
      %x = arith.remui %pix, %c56 : index
      %row = arith.divui %pix, %c56 : index
      %rowbase = arith.muli %row, %c28 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c96 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<1505280xf32>
      %b = memref.load %odd[%addr] : memref<1505280xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<3010560xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 301056 : index
    %channels = arith.constant 96 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<3010560xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<3010560xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<21504xf32>
        memref.store %t2, %partial2[%out_index] : memref<21504xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<3010560xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 96 : index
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
        %shift = memref.load %x[%channel] : memref<3010560xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_3(%x: memref<3010560xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<3010560xf32>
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
      memref.store %tail0, %y[%i] : memref<3010560xf32>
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

  func.func @conv_nhwc_gemm_1(%a: memref<3010560xf32>, %b: memref<6144xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<3010560xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<2007040xf32>, %out: memref<752640xf32>, %count: index) {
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
      %v0 = memref.load %w[%src] : memref<2007040xf32>
      memref.store %v0, %out[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<752640xf32>, %partial: memref<5376xf32>, %partial2: memref<5376xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 75264 : index
    %channels = arith.constant 24 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<752640xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<752640xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<5376xf32>
        memref.store %t2, %partial2[%out_index] : memref<5376xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<752640xf32>, %partial: memref<5376xf32>, %partial2: memref<5376xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %variance: memref<24xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 24 : index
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
        %shift = memref.load %x[%channel] : memref<752640xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<5376xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<5376xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<24xf32>, %running_var: memref<24xf32>, %save_mean: memref<24xf32>, %variance: memref<24xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<24xf32>
      %mean = memref.load %save_mean[%i] : memref<24xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<24xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<24xf32>
      %old_var = memref.load %running_var[%i] : memref<24xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<24xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_4(%x: memref<752640xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %y: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 24 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<752640xf32>
      %mean = memref.load %save_mean[%channel] : memref<24xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<24xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<24xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<24xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_2(%a: memref<752640xf32>, %b: memref<3456xf32>, %c: memref<4515840xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<752640xf32>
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
        memref.store %dot, %c[%c_index] : memref<4515840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_5(%x: memref<4515840xf32>, %partial: memref<32256xf32>, %partial2: memref<32256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 451584 : index
    %channels = arith.constant 144 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<4515840xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<4515840xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<32256xf32>
        memref.store %t2, %partial2[%out_index] : memref<32256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_5(%x: memref<4515840xf32>, %partial: memref<32256xf32>, %partial2: memref<32256xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 144 : index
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
        %shift = memref.load %x[%channel] : memref<4515840xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<32256xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<32256xf32>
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

  func.func @bn_update_0(%running_mean: memref<144xf32>, %running_var: memref<144xf32>, %save_mean: memref<144xf32>, %variance: memref<144xf32>, %count: index) {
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

  func.func @bn_apply_5(%x: memref<4515840xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<4515840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<4515840xf32>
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
      memref.store %tail0, %y[%i] : memref<4515840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @depthwise_pair_1(%input: memref<4515840xf32>, %weight: memref<1296xf32>, %even: memref<2257920xf32>, %odd: memref<2257920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    %c28 = arith.constant 28 : index
    %c56 = arith.constant 56 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c451584 = arith.constant 451584 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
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
      %pair = arith.remui %pixel, %c28 : index
      %row = arith.divui %pixel, %c28 : index
      %oy = arith.remui %row, %c56 : index
      %batch = arith.divui %row, %c56 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c451584 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c57 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c55 : index
      %x0 = arith.remui %x0shift, %c56 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c57 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c55 : index
      %x1 = arith.remui %x1shift, %c56 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c57 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c55 : index
      %x2 = arith.remui %x2shift, %c56 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c57 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c55 : index
      %x3 = arith.remui %x3shift, %c56 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c57 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c55 : index
      %y0 = arith.remui %y0shift, %c56 : index
      %row0 = arith.muli %y0, %c56 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c144 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<4515840xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c144 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<4515840xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c144 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<4515840xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c144 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<4515840xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<1296xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<1296xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<1296xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c57 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c55 : index
      %y1 = arith.remui %y1shift, %c56 : index
      %row1 = arith.muli %y1, %c56 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c144 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<4515840xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c144 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<4515840xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c144 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<4515840xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c144 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<4515840xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<1296xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<1296xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<1296xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c57 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c55 : index
      %y2 = arith.remui %y2shift, %c56 : index
      %row2 = arith.muli %y2, %c56 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c144 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<4515840xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c144 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<4515840xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c144 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<4515840xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c144 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<4515840xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<1296xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<1296xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<1296xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<2257920xf32>
      memref.store %sum1_8, %odd[%i] : memref<2257920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_1(%even: memref<2257920xf32>, %odd: memref<2257920xf32>, %out: memref<4515840xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c56 = arith.constant 56 : index
    %c28 = arith.constant 28 : index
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
      %x = arith.remui %pix, %c56 : index
      %row = arith.divui %pix, %c56 : index
      %rowbase = arith.muli %row, %c28 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c144 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<2257920xf32>
      %b = memref.load %odd[%addr] : memref<2257920xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<4515840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_1(%w: memref<3456xf32>, %out: memref<9216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    %c1 = arith.constant 1 : index
    %c24 = arith.constant 24 : index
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
      %live = arith.cmpi ult, %o, %c24 : index
      %oo = arith.remui %o, %c24 : index
      %oi = arith.muli %oo, %c144 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<3456xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<9216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_3(%a: memref<4515840xf32>, %b: memref<9216xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<4515840xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depthwise_pair_2(%input: memref<4515840xf32>, %weight: memref<1296xf32>, %even: memref<564480xf32>, %odd: memref<564480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    %c14 = arith.constant 14 : index
    %c28 = arith.constant 28 : index
    %c2 = arith.constant 2 : index
    %c451584 = arith.constant 451584 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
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
      %pair = arith.remui %pixel, %c14 : index
      %row = arith.divui %pixel, %c14 : index
      %oy = arith.remui %row, %c28 : index
      %batch = arith.divui %row, %c28 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c451584 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c57 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c55 : index
      %x0 = arith.remui %x0shift, %c56 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c57 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c55 : index
      %x1 = arith.remui %x1shift, %c56 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c57 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c55 : index
      %x2 = arith.remui %x2shift, %c56 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c57 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c55 : index
      %x3 = arith.remui %x3shift, %c56 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c57 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c55 : index
      %x4 = arith.remui %x4shift, %c56 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c57 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c55 : index
      %y0 = arith.remui %y0shift, %c56 : index
      %row0 = arith.muli %y0, %c56 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c144 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<4515840xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c144 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<4515840xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c144 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<4515840xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c144 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<4515840xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c144 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<4515840xf32>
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
      %y1hi = arith.cmpi ult, %y1p, %c57 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c55 : index
      %y1 = arith.remui %y1shift, %c56 : index
      %row1 = arith.muli %y1, %c56 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c144 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<4515840xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c144 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<4515840xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c144 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<4515840xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c144 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<4515840xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c144 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<4515840xf32>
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
      %y2hi = arith.cmpi ult, %y2p, %c57 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c55 : index
      %y2 = arith.remui %y2shift, %c56 : index
      %row2 = arith.muli %y2, %c56 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c144 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<4515840xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c144 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<4515840xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c144 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<4515840xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c144 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<4515840xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c144 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<4515840xf32>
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
      memref.store %sum0_8, %even[%i] : memref<564480xf32>
      memref.store %sum1_8, %odd[%i] : memref<564480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_2(%even: memref<564480xf32>, %odd: memref<564480xf32>, %out: memref<1128960xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c28 = arith.constant 28 : index
    %c14 = arith.constant 14 : index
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
      %x = arith.remui %pix, %c28 : index
      %row = arith.divui %pix, %c28 : index
      %rowbase = arith.muli %row, %c14 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c144 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<564480xf32>
      %b = memref.load %odd[%addr] : memref<564480xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<1128960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_6(%x: memref<1128960xf32>, %partial: memref<23040xf32>, %partial2: memref<23040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 112896 : index
    %channels = arith.constant 144 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<1128960xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<1128960xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<23040xf32>
        memref.store %t2, %partial2[%out_index] : memref<23040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_6(%x: memref<1128960xf32>, %partial: memref<23040xf32>, %partial2: memref<23040xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %running_mean: memref<144xf32>, %running_var: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 144 : index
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
        %shift = memref.load %x[%channel] : memref<1128960xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<23040xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<23040xf32>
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

  func.func @bn_apply_6(%x: memref<1128960xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<1128960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1128960xf32>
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
      memref.store %tail0, %y[%i] : memref<1128960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_2(%w: memref<4608xf32>, %out: memref<9216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c36 = arith.constant 36 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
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
      %live = arith.cmpi ult, %o, %c32 : index
      %oo = arith.remui %o, %c32 : index
      %oi = arith.muli %oo, %c144 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<4608xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<9216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_4(%a: memref<1128960xf32>, %b: memref<9216xf32>, %c: memref<501760xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<1128960xf32>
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
        memref.store %dot, %c[%c_index] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_1(%w: memref<501760xf32>, %out: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c8 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<501760xf32>
      memref.store %v0, %out[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_7(%x: memref<250880xf32>, %partial: memref<5120xf32>, %partial2: memref<5120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 25088 : index
    %channels = arith.constant 32 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<250880xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<250880xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<5120xf32>
        memref.store %t2, %partial2[%out_index] : memref<5120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_7(%x: memref<250880xf32>, %partial: memref<5120xf32>, %partial2: memref<5120xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %running_mean: memref<32xf32>, %running_var: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 32 : index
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
        %shift = memref.load %x[%channel] : memref<250880xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<5120xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<5120xf32>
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

  func.func @bn_apply_7(%x: memref<250880xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<250880xf32>
      %mean = memref.load %save_mean[%channel] : memref<32xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<32xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<32xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<32xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_5(%a: memref<250880xf32>, %b: memref<6144xf32>, %c: memref<1505280xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 192 : index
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
          %av = memref.load %a[%a_index] : memref<250880xf32>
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
        memref.store %dot, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_8(%x: memref<1505280xf32>, %partial: memref<30720xf32>, %partial2: memref<30720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 150528 : index
    %channels = arith.constant 192 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<1505280xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<1505280xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<30720xf32>
        memref.store %t2, %partial2[%out_index] : memref<30720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_8(%x: memref<1505280xf32>, %partial: memref<30720xf32>, %partial2: memref<30720xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %running_mean: memref<192xf32>, %running_var: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 192 : index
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
        %shift = memref.load %x[%channel] : memref<1505280xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<30720xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<30720xf32>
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

  func.func @bn_apply_8(%x: memref<1505280xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 192 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1505280xf32>
      %mean = memref.load %save_mean[%channel] : memref<192xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<192xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<192xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<192xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @depthwise_pair_3(%input: memref<1505280xf32>, %weight: memref<1728xf32>, %even: memref<752640xf32>, %odd: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c48 = arith.constant 48 : index
    %c14 = arith.constant 14 : index
    %c28 = arith.constant 28 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c150528 = arith.constant 150528 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c3 = arith.constant 3 : index
    %c192 = arith.constant 192 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c48 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c48 : index
      %pair = arith.remui %pixel, %c14 : index
      %row = arith.divui %pixel, %c14 : index
      %oy = arith.remui %row, %c28 : index
      %batch = arith.divui %row, %c28 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c150528 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c29 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c27 : index
      %x0 = arith.remui %x0shift, %c28 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c29 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c27 : index
      %x1 = arith.remui %x1shift, %c28 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c29 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c27 : index
      %x2 = arith.remui %x2shift, %c28 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c29 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c27 : index
      %x3 = arith.remui %x3shift, %c28 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c29 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c27 : index
      %y0 = arith.remui %y0shift, %c28 : index
      %row0 = arith.muli %y0, %c28 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c192 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<1505280xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c192 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<1505280xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c192 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<1505280xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c192 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<1505280xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<1728xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<1728xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<1728xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c29 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c27 : index
      %y1 = arith.remui %y1shift, %c28 : index
      %row1 = arith.muli %y1, %c28 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c192 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<1505280xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c192 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<1505280xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c192 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<1505280xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c192 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<1505280xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<1728xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<1728xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<1728xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c29 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c27 : index
      %y2 = arith.remui %y2shift, %c28 : index
      %row2 = arith.muli %y2, %c28 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c192 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<1505280xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c192 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<1505280xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c192 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<1505280xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c192 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<1505280xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<1728xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<1728xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<1728xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<752640xf32>
      memref.store %sum1_8, %odd[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_3(%even: memref<752640xf32>, %odd: memref<752640xf32>, %out: memref<1505280xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c28 = arith.constant 28 : index
    %c14 = arith.constant 14 : index
    %c192 = arith.constant 192 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c48 = arith.constant 48 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c48 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c48 : index
      %x = arith.remui %pix, %c28 : index
      %row = arith.divui %pix, %c28 : index
      %rowbase = arith.muli %row, %c14 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c192 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<752640xf32>
      %b = memref.load %odd[%addr] : memref<752640xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_3(%w: memref<6144xf32>, %out: memref<12288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c48 = arith.constant 48 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c48 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c48 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c32 : index
      %oo = arith.remui %o, %c32 : index
      %oi = arith.muli %oo, %c192 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<6144xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<12288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_6(%a: memref<1505280xf32>, %b: memref<12288xf32>, %c: memref<501760xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 192 : index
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
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<12288xf32>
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
        memref.store %dot, %c[%c_index] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depthwise_pair_4(%input: memref<1505280xf32>, %weight: memref<1728xf32>, %even: memref<188160xf32>, %odd: memref<188160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c48 = arith.constant 48 : index
    %c7 = arith.constant 7 : index
    %c14 = arith.constant 14 : index
    %c2 = arith.constant 2 : index
    %c150528 = arith.constant 150528 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %c3 = arith.constant 3 : index
    %c192 = arith.constant 192 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c48 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c48 : index
      %pair = arith.remui %pixel, %c7 : index
      %row = arith.divui %pixel, %c7 : index
      %oy = arith.remui %row, %c14 : index
      %batch = arith.divui %row, %c14 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c150528 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c29 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c27 : index
      %x0 = arith.remui %x0shift, %c28 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c29 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c27 : index
      %x1 = arith.remui %x1shift, %c28 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c29 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c27 : index
      %x2 = arith.remui %x2shift, %c28 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c29 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c27 : index
      %x3 = arith.remui %x3shift, %c28 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c29 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c27 : index
      %x4 = arith.remui %x4shift, %c28 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c29 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c27 : index
      %y0 = arith.remui %y0shift, %c28 : index
      %row0 = arith.muli %y0, %c28 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c192 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<1505280xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c192 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<1505280xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c192 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<1505280xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c192 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<1505280xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c192 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<1505280xf32>
      %t0_4 = arith.select %t0_4ok, %t0_4raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<1728xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_2, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<1728xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_3, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<1728xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_4, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c29 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c27 : index
      %y1 = arith.remui %y1shift, %c28 : index
      %row1 = arith.muli %y1, %c28 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c192 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<1505280xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c192 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<1505280xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c192 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<1505280xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c192 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<1505280xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c192 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<1505280xf32>
      %t1_4 = arith.select %t1_4ok, %t1_4raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<1728xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_2, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<1728xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_3, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<1728xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_4, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c29 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c27 : index
      %y2 = arith.remui %y2shift, %c28 : index
      %row2 = arith.muli %y2, %c28 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c192 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<1505280xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c192 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<1505280xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c192 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<1505280xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c192 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<1505280xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c192 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<1505280xf32>
      %t2_4 = arith.select %t2_4ok, %t2_4raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<1728xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_2, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<1728xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_3, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<1728xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_4, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<188160xf32>
      memref.store %sum1_8, %odd[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_4(%even: memref<188160xf32>, %odd: memref<188160xf32>, %out: memref<376320xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c7 = arith.constant 7 : index
    %c192 = arith.constant 192 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c48 = arith.constant 48 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c48 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c48 : index
      %x = arith.remui %pix, %c14 : index
      %row = arith.divui %pix, %c14 : index
      %rowbase = arith.muli %row, %c7 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c192 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<188160xf32>
      %b = memref.load %odd[%addr] : memref<188160xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats(%x: memref<376320xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %running_mean: memref<192xf32>, %running_var: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 37632 : index
    %channels = arith.constant 192 : index
    %d = arith.constant 1960 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<376320xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<376320xf32>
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

  func.func @bn_apply_9(%x: memref<376320xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 192 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<376320xf32>
      %mean = memref.load %save_mean[%channel] : memref<192xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<192xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<192xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<192xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<376320xf32>, %b: memref<12288xf32>, %c: memref<376320xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 192 : index
    %rb = arith.constant 1960 : index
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
          %av = memref.load %a[%a_index] : memref<376320xf32>
          %bv = memref.load %b[%b_index] : memref<12288xf32>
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
        memref.store %dot, %c[%c_index] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<376320xf32>, %out: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c125440 = arith.constant 125440 : index
    %c250880 = arith.constant 250880 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<376320xf32>
      %q1 = arith.addi %i, %c125440 : index
      %v1 = memref.load %w[%q1] : memref<376320xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c250880 : index
      %v2 = memref.load %w[%q2] : memref<376320xf32>
      %s2 = arith.addf %s1, %v2 : f32
      memref.store %s2, %out[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_0(%x: memref<125440xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 12544 : index
    %channels = arith.constant 64 : index
    %d = arith.constant 1960 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<125440xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<125440xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_10(%x: memref<125440xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<125440xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_7(%a: memref<125440xf32>, %b: memref<24576xf32>, %c: memref<752640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 384 : index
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
          %av = memref.load %a[%a_index] : memref<125440xf32>
          %bv = memref.load %b[%b_index] : memref<24576xf32>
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
        memref.store %dot, %c[%c_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_1(%x: memref<752640xf32>, %save_mean: memref<384xf32>, %save_invstd: memref<384xf32>, %variance: memref<384xf32>, %running_mean: memref<384xf32>, %running_var: memref<384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 75264 : index
    %channels = arith.constant 384 : index
    %d = arith.constant 1960 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<752640xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<752640xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<384xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<384xf32>
        memref.store %var, %variance[%slot_index] : memref<384xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<384xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<384xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<384xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<384xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_11(%x: memref<752640xf32>, %save_mean: memref<384xf32>, %save_invstd: memref<384xf32>, %weight: memref<384xf32>, %bias: memref<384xf32>, %y: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 384 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<752640xf32>
      %mean = memref.load %save_mean[%channel] : memref<384xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<384xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<384xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<384xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @depthwise_pair_5(%input: memref<752640xf32>, %weight: memref<3456xf32>, %even: memref<376320xf32>, %odd: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c96 = arith.constant 96 : index
    %c7 = arith.constant 7 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c75264 = arith.constant 75264 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c3 = arith.constant 3 : index
    %c384 = arith.constant 384 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c96 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c96 : index
      %pair = arith.remui %pixel, %c7 : index
      %row = arith.divui %pixel, %c7 : index
      %oy = arith.remui %row, %c14 : index
      %batch = arith.divui %row, %c14 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c75264 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c15 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c13 : index
      %x0 = arith.remui %x0shift, %c14 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c15 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c13 : index
      %x1 = arith.remui %x1shift, %c14 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c15 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c13 : index
      %x2 = arith.remui %x2shift, %c14 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c15 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c13 : index
      %x3 = arith.remui %x3shift, %c14 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c15 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c13 : index
      %y0 = arith.remui %y0shift, %c14 : index
      %row0 = arith.muli %y0, %c14 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c384 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<752640xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c384 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<752640xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c384 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<752640xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c384 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<752640xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<3456xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<3456xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<3456xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c15 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c13 : index
      %y1 = arith.remui %y1shift, %c14 : index
      %row1 = arith.muli %y1, %c14 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c384 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<752640xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c384 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<752640xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c384 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<752640xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c384 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<752640xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<3456xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<3456xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<3456xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c15 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c13 : index
      %y2 = arith.remui %y2shift, %c14 : index
      %row2 = arith.muli %y2, %c14 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c384 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<752640xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c384 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<752640xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c384 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<752640xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c384 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<752640xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<3456xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<3456xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<3456xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<376320xf32>
      memref.store %sum1_8, %odd[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_5(%even: memref<376320xf32>, %odd: memref<376320xf32>, %out: memref<752640xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c7 = arith.constant 7 : index
    %c384 = arith.constant 384 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c96 = arith.constant 96 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c96 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c96 : index
      %x = arith.remui %pix, %c14 : index
      %row = arith.divui %pix, %c14 : index
      %rowbase = arith.muli %row, %c7 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c384 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<376320xf32>
      %b = memref.load %odd[%addr] : memref<376320xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<752640xf32>, %b: memref<24576xf32>, %c: memref<752640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 384 : index
    %rb = arith.constant 1960 : index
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
          %av = memref.load %a[%a_index] : memref<752640xf32>
          %bv = memref.load %b[%b_index] : memref<24576xf32>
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
        memref.store %dot, %c[%c_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_3(%w: memref<752640xf32>, %out: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c125440 = arith.constant 125440 : index
    %c250880 = arith.constant 250880 : index
    %c376320 = arith.constant 376320 : index
    %c501760 = arith.constant 501760 : index
    %c627200 = arith.constant 627200 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<752640xf32>
      %q1 = arith.addi %i, %c125440 : index
      %v1 = memref.load %w[%q1] : memref<752640xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c250880 : index
      %v2 = memref.load %w[%q2] : memref<752640xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c376320 : index
      %v3 = memref.load %w[%q3] : memref<752640xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c501760 : index
      %v4 = memref.load %w[%q4] : memref<752640xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c627200 : index
      %v5 = memref.load %w[%q5] : memref<752640xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<125440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<752640xf32>, %b: memref<36864xf32>, %c: memref<1128960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 96 : index
    %pb = arith.constant 384 : index
    %rb = arith.constant 1960 : index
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
          %av = memref.load %a[%a_index] : memref<752640xf32>
          %bv = memref.load %b[%b_index] : memref<36864xf32>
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
        memref.store %dot, %c[%c_index] : memref<1128960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_4(%w: memref<1128960xf32>, %out: memref<188160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c188160 = arith.constant 188160 : index
    %c376320 = arith.constant 376320 : index
    %c564480 = arith.constant 564480 : index
    %c752640 = arith.constant 752640 : index
    %c940800 = arith.constant 940800 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1128960xf32>
      %q1 = arith.addi %i, %c188160 : index
      %v1 = memref.load %w[%q1] : memref<1128960xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c376320 : index
      %v2 = memref.load %w[%q2] : memref<1128960xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c564480 : index
      %v3 = memref.load %w[%q3] : memref<1128960xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c752640 : index
      %v4 = memref.load %w[%q4] : memref<1128960xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c940800 : index
      %v5 = memref.load %w[%q5] : memref<1128960xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_2(%x: memref<188160xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 18816 : index
    %channels = arith.constant 96 : index
    %d = arith.constant 1960 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<188160xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<188160xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_12(%x: memref<188160xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<188160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<188160xf32>
      %mean = memref.load %save_mean[%channel] : memref<96xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<96xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<96xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<96xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<188160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_8(%a: memref<188160xf32>, %b: memref<55296xf32>, %c: memref<1128960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<188160xf32>
          %bv = memref.load %b[%b_index] : memref<55296xf32>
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
        memref.store %dot, %c[%c_index] : memref<1128960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_3(%x: memref<1128960xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %variance: memref<576xf32>, %running_mean: memref<576xf32>, %running_var: memref<576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 112896 : index
    %channels = arith.constant 576 : index
    %d = arith.constant 1960 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44F50000 : f32
    %fdegrees = arith.constant 0x44F4E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<1128960xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<1128960xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<576xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<576xf32>
        memref.store %var, %variance[%slot_index] : memref<576xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<576xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<576xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<576xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<576xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_13(%x: memref<1128960xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %weight: memref<576xf32>, %bias: memref<576xf32>, %y: memref<1128960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 576 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1128960xf32>
      %mean = memref.load %save_mean[%channel] : memref<576xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<576xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<576xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<576xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<1128960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @depthwise_pair_6(%input: memref<1128960xf32>, %weight: memref<5184xf32>, %even: memref<564480xf32>, %odd: memref<564480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c144 = arith.constant 144 : index
    %c7 = arith.constant 7 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c112896 = arith.constant 112896 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c3 = arith.constant 3 : index
    %c576 = arith.constant 576 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c144 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c144 : index
      %pair = arith.remui %pixel, %c7 : index
      %row = arith.divui %pixel, %c7 : index
      %oy = arith.remui %row, %c14 : index
      %batch = arith.divui %row, %c14 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c112896 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c15 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c13 : index
      %x0 = arith.remui %x0shift, %c14 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c15 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c13 : index
      %x1 = arith.remui %x1shift, %c14 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c15 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c13 : index
      %x2 = arith.remui %x2shift, %c14 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c15 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c13 : index
      %x3 = arith.remui %x3shift, %c14 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c15 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c13 : index
      %y0 = arith.remui %y0shift, %c14 : index
      %row0 = arith.muli %y0, %c14 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c576 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<1128960xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c576 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<1128960xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c576 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<1128960xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c576 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<1128960xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<5184xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<5184xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<5184xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c15 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c13 : index
      %y1 = arith.remui %y1shift, %c14 : index
      %row1 = arith.muli %y1, %c14 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c576 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<1128960xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c576 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<1128960xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c576 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<1128960xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c576 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<1128960xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<5184xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<5184xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<5184xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c15 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c13 : index
      %y2 = arith.remui %y2shift, %c14 : index
      %row2 = arith.muli %y2, %c14 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c576 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<1128960xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c576 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<1128960xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c576 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<1128960xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c576 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<1128960xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<5184xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<5184xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<5184xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<564480xf32>
      memref.store %sum1_8, %odd[%i] : memref<564480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_6(%even: memref<564480xf32>, %odd: memref<564480xf32>, %out: memref<1128960xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c7 = arith.constant 7 : index
    %c576 = arith.constant 576 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c144 = arith.constant 144 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c144 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c144 : index
      %x = arith.remui %pix, %c14 : index
      %row = arith.divui %pix, %c14 : index
      %rowbase = arith.muli %row, %c7 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c576 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<564480xf32>
      %b = memref.load %odd[%addr] : memref<564480xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<1128960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<1128960xf32>, %b: memref<55296xf32>, %c: memref<1128960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 96 : index
    %pb = arith.constant 576 : index
    %rb = arith.constant 1960 : index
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
          %av = memref.load %a[%a_index] : memref<1128960xf32>
          %bv = memref.load %b[%b_index] : memref<55296xf32>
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
        memref.store %dot, %c[%c_index] : memref<1128960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depthwise_pair_7(%input: memref<1128960xf32>, %weight: memref<5184xf32>, %even: memref<161280xf32>, %odd: memref<161280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c144 = arith.constant 144 : index
    %c7 = arith.constant 7 : index
    %c2 = arith.constant 2 : index
    %c112896 = arith.constant 112896 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %c3 = arith.constant 3 : index
    %c576 = arith.constant 576 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c144 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c144 : index
      %pair = arith.remui %pixel, %c4 : index
      %row = arith.divui %pixel, %c4 : index
      %oy = arith.remui %row, %c7 : index
      %batch = arith.divui %row, %c7 : index
      %sy = arith.muli %oy, %c2 : index
      %sx = arith.muli %pair, %c4 : index
      %image = arith.muli %batch, %c112896 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c15 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c13 : index
      %x0 = arith.remui %x0shift, %c14 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c15 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c13 : index
      %x1 = arith.remui %x1shift, %c14 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c15 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c13 : index
      %x2 = arith.remui %x2shift, %c14 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c15 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c13 : index
      %x3 = arith.remui %x3shift, %c14 : index
      %x4p = arith.addi %sx, %c4 : index
      %x4lo = arith.cmpi uge, %x4p, %c1 : index
      %x4hi = arith.cmpi ult, %x4p, %c15 : index
      %x4ok = arith.andi %x4lo, %x4hi : i1
      %x4shift = arith.addi %x4p, %c13 : index
      %x4 = arith.remui %x4shift, %c14 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c15 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c13 : index
      %y0 = arith.remui %y0shift, %c14 : index
      %row0 = arith.muli %y0, %c14 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c576 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<1128960xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c576 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<1128960xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c576 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<1128960xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c576 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<1128960xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %t0_4ok = arith.andi %y0ok, %x4ok : i1
      %t0_4xy = arith.addi %row0, %x4 : index
      %t0_4site = arith.muli %t0_4xy, %c576 : index
      %t0_4base = arith.addi %image, %t0_4site : index
      %t0_4packet = arith.addi %t0_4base, %chanbase : index
      %t0_4addr = arith.addi %t0_4packet, %lane : index
      %t0_4raw = memref.load %input[%t0_4addr] : memref<1128960xf32>
      %t0_4 = arith.select %t0_4ok, %t0_4raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<5184xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_2, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<5184xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_3, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<5184xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_4, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c15 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c13 : index
      %y1 = arith.remui %y1shift, %c14 : index
      %row1 = arith.muli %y1, %c14 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c576 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<1128960xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c576 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<1128960xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c576 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<1128960xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c576 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<1128960xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %t1_4ok = arith.andi %y1ok, %x4ok : i1
      %t1_4xy = arith.addi %row1, %x4 : index
      %t1_4site = arith.muli %t1_4xy, %c576 : index
      %t1_4base = arith.addi %image, %t1_4site : index
      %t1_4packet = arith.addi %t1_4base, %chanbase : index
      %t1_4addr = arith.addi %t1_4packet, %lane : index
      %t1_4raw = memref.load %input[%t1_4addr] : memref<1128960xf32>
      %t1_4 = arith.select %t1_4ok, %t1_4raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<5184xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_2, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<5184xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_3, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<5184xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_4, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c15 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c13 : index
      %y2 = arith.remui %y2shift, %c14 : index
      %row2 = arith.muli %y2, %c14 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c576 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<1128960xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c576 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<1128960xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c576 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<1128960xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c576 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<1128960xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %t2_4ok = arith.andi %y2ok, %x4ok : i1
      %t2_4xy = arith.addi %row2, %x4 : index
      %t2_4site = arith.muli %t2_4xy, %c576 : index
      %t2_4base = arith.addi %image, %t2_4site : index
      %t2_4packet = arith.addi %t2_4base, %chanbase : index
      %t2_4addr = arith.addi %t2_4packet, %lane : index
      %t2_4raw = memref.load %input[%t2_4addr] : memref<1128960xf32>
      %t2_4 = arith.select %t2_4ok, %t2_4raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<5184xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_2, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<5184xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_3, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<5184xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_4, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<161280xf32>
      memref.store %sum1_8, %odd[%i] : memref<161280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_7(%even: memref<161280xf32>, %odd: memref<161280xf32>, %out: memref<282240xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c4 = arith.constant 4 : index
    %c576 = arith.constant 576 : index
    %c2 = arith.constant 2 : index
    %c144 = arith.constant 144 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c144 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c144 : index
      %x = arith.remui %pix, %c7 : index
      %row = arith.divui %pix, %c7 : index
      %rowbase = arith.muli %row, %c4 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c576 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<161280xf32>
      %b = memref.load %odd[%addr] : memref<161280xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<282240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_4(%x: memref<282240xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %variance: memref<576xf32>, %running_mean: memref<576xf32>, %running_var: memref<576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 28224 : index
    %channels = arith.constant 576 : index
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
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<282240xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<282240xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<576xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<576xf32>
        memref.store %var, %variance[%slot_index] : memref<576xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<576xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<576xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<576xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<576xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_14(%x: memref<282240xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %weight: memref<576xf32>, %bias: memref<576xf32>, %y: memref<282240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 576 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<282240xf32>
      %mean = memref.load %save_mean[%channel] : memref<576xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<576xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<576xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<576xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<282240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<282240xf32>, %b: memref<92160xf32>, %c: memref<470400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 160 : index
    %pb = arith.constant 576 : index
    %rb = arith.constant 490 : index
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
          %av = memref.load %a[%a_index] : memref<282240xf32>
          %bv = memref.load %b[%b_index] : memref<92160xf32>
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
        memref.store %dot, %c[%c_index] : memref<470400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_5(%w: memref<470400xf32>, %out: memref<78400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c78400 = arith.constant 78400 : index
    %c156800 = arith.constant 156800 : index
    %c235200 = arith.constant 235200 : index
    %c313600 = arith.constant 313600 : index
    %c392000 = arith.constant 392000 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<470400xf32>
      %q1 = arith.addi %i, %c78400 : index
      %v1 = memref.load %w[%q1] : memref<470400xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c156800 : index
      %v2 = memref.load %w[%q2] : memref<470400xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c235200 : index
      %v3 = memref.load %w[%q3] : memref<470400xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c313600 : index
      %v4 = memref.load %w[%q4] : memref<470400xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c392000 : index
      %v5 = memref.load %w[%q5] : memref<470400xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<78400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_5(%x: memref<78400xf32>, %save_mean: memref<160xf32>, %save_invstd: memref<160xf32>, %variance: memref<160xf32>, %running_mean: memref<160xf32>, %running_var: memref<160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 7840 : index
    %channels = arith.constant 160 : index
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
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<78400xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<78400xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<160xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<160xf32>
        memref.store %var, %variance[%slot_index] : memref<160xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<160xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<160xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<160xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<160xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_15(%x: memref<78400xf32>, %save_mean: memref<160xf32>, %save_invstd: memref<160xf32>, %weight: memref<160xf32>, %bias: memref<160xf32>, %y: memref<78400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 160 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<78400xf32>
      %mean = memref.load %save_mean[%channel] : memref<160xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<160xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<160xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<160xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<78400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_4(%a: memref<78400xf32>, %b: memref<153600xf32>, %c: memref<940800xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 160 : index
    %n = arith.constant 960 : index
    %pb = arith.constant 160 : index
    %rb = arith.constant 490 : index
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
          %av = memref.load %a[%a_index] : memref<78400xf32>
          %bv = memref.load %b[%b_index] : memref<153600xf32>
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
        memref.store %dot, %c[%c_index] : memref<940800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_6(%w: memref<940800xf32>, %out: memref<470400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c470400 = arith.constant 470400 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<940800xf32>
      %q1 = arith.addi %i, %c470400 : index
      %v1 = memref.load %w[%q1] : memref<940800xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<470400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_6(%x: memref<470400xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %variance: memref<960xf32>, %running_mean: memref<960xf32>, %running_var: memref<960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 47040 : index
    %channels = arith.constant 960 : index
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
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<470400xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<470400xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<960xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<960xf32>
        memref.store %var, %variance[%slot_index] : memref<960xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<960xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<960xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<960xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<960xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_16(%x: memref<470400xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %weight: memref<960xf32>, %bias: memref<960xf32>, %y: memref<470400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 960 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<470400xf32>
      %mean = memref.load %save_mean[%channel] : memref<960xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<960xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<960xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<960xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<470400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @depthwise_pair_8(%input: memref<470400xf32>, %weight: memref<8640xf32>, %even: memref<268800xf32>, %odd: memref<268800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c4 = arith.constant 4 : index
    %c240 = arith.constant 240 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c47040 = arith.constant 47040 : index
    %c9 = arith.constant 9 : index
    %c0 = arith.constant 0 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %c3 = arith.constant 3 : index
    %c960 = arith.constant 960 : index
    %c5 = arith.constant 5 : index
    scf.for %i = %zero to %count step %one {
      %group = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %cp = arith.remui %group, %c240 : index
      %chanbase = arith.muli %cp, %c4 : index
      %chan = arith.addi %chanbase, %lane : index
      %pixel = arith.divui %group, %c240 : index
      %pair = arith.remui %pixel, %c4 : index
      %row = arith.divui %pixel, %c4 : index
      %oy = arith.remui %row, %c7 : index
      %batch = arith.divui %row, %c7 : index
      %sy = arith.muli %oy, %c1 : index
      %sx = arith.muli %pair, %c2 : index
      %image = arith.muli %batch, %c47040 : index
      %wbase = arith.muli %chan, %c9 : index
      %x0p = arith.addi %sx, %c0 : index
      %x0lo = arith.cmpi uge, %x0p, %c1 : index
      %x0hi = arith.cmpi ult, %x0p, %c8 : index
      %x0ok = arith.andi %x0lo, %x0hi : i1
      %x0shift = arith.addi %x0p, %c6 : index
      %x0 = arith.remui %x0shift, %c7 : index
      %x1p = arith.addi %sx, %c1 : index
      %x1lo = arith.cmpi uge, %x1p, %c1 : index
      %x1hi = arith.cmpi ult, %x1p, %c8 : index
      %x1ok = arith.andi %x1lo, %x1hi : i1
      %x1shift = arith.addi %x1p, %c6 : index
      %x1 = arith.remui %x1shift, %c7 : index
      %x2p = arith.addi %sx, %c2 : index
      %x2lo = arith.cmpi uge, %x2p, %c1 : index
      %x2hi = arith.cmpi ult, %x2p, %c8 : index
      %x2ok = arith.andi %x2lo, %x2hi : i1
      %x2shift = arith.addi %x2p, %c6 : index
      %x2 = arith.remui %x2shift, %c7 : index
      %x3p = arith.addi %sx, %c3 : index
      %x3lo = arith.cmpi uge, %x3p, %c1 : index
      %x3hi = arith.cmpi ult, %x3p, %c8 : index
      %x3ok = arith.andi %x3lo, %x3hi : i1
      %x3shift = arith.addi %x3p, %c6 : index
      %x3 = arith.remui %x3shift, %c7 : index
      %y0p = arith.addi %sy, %c0 : index
      %y0lo = arith.cmpi uge, %y0p, %c1 : index
      %y0hi = arith.cmpi ult, %y0p, %c8 : index
      %y0ok = arith.andi %y0lo, %y0hi : i1
      %y0shift = arith.addi %y0p, %c6 : index
      %y0 = arith.remui %y0shift, %c7 : index
      %row0 = arith.muli %y0, %c7 : index
      %t0_0ok = arith.andi %y0ok, %x0ok : i1
      %t0_0xy = arith.addi %row0, %x0 : index
      %t0_0site = arith.muli %t0_0xy, %c960 : index
      %t0_0base = arith.addi %image, %t0_0site : index
      %t0_0packet = arith.addi %t0_0base, %chanbase : index
      %t0_0addr = arith.addi %t0_0packet, %lane : index
      %t0_0raw = memref.load %input[%t0_0addr] : memref<470400xf32>
      %t0_0 = arith.select %t0_0ok, %t0_0raw, %f00000000 : f32
      %t0_1ok = arith.andi %y0ok, %x1ok : i1
      %t0_1xy = arith.addi %row0, %x1 : index
      %t0_1site = arith.muli %t0_1xy, %c960 : index
      %t0_1base = arith.addi %image, %t0_1site : index
      %t0_1packet = arith.addi %t0_1base, %chanbase : index
      %t0_1addr = arith.addi %t0_1packet, %lane : index
      %t0_1raw = memref.load %input[%t0_1addr] : memref<470400xf32>
      %t0_1 = arith.select %t0_1ok, %t0_1raw, %f00000000 : f32
      %t0_2ok = arith.andi %y0ok, %x2ok : i1
      %t0_2xy = arith.addi %row0, %x2 : index
      %t0_2site = arith.muli %t0_2xy, %c960 : index
      %t0_2base = arith.addi %image, %t0_2site : index
      %t0_2packet = arith.addi %t0_2base, %chanbase : index
      %t0_2addr = arith.addi %t0_2packet, %lane : index
      %t0_2raw = memref.load %input[%t0_2addr] : memref<470400xf32>
      %t0_2 = arith.select %t0_2ok, %t0_2raw, %f00000000 : f32
      %t0_3ok = arith.andi %y0ok, %x3ok : i1
      %t0_3xy = arith.addi %row0, %x3 : index
      %t0_3site = arith.muli %t0_3xy, %c960 : index
      %t0_3base = arith.addi %image, %t0_3site : index
      %t0_3packet = arith.addi %t0_3base, %chanbase : index
      %t0_3addr = arith.addi %t0_3packet, %lane : index
      %t0_3raw = memref.load %input[%t0_3addr] : memref<470400xf32>
      %t0_3 = arith.select %t0_3ok, %t0_3raw, %f00000000 : f32
      %wi0 = arith.addi %wbase, %c0 : index
      %w0 = memref.load %weight[%wi0] : memref<8640xf32>
      %sum0_0 = math.fma %t0_0, %w0, %f00000000 : f32
      %sum1_0 = math.fma %t0_1, %w0, %f00000000 : f32
      %wi1 = arith.addi %wbase, %c1 : index
      %w1 = memref.load %weight[%wi1] : memref<8640xf32>
      %sum0_1 = math.fma %t0_1, %w1, %sum0_0 : f32
      %sum1_1 = math.fma %t0_2, %w1, %sum1_0 : f32
      %wi2 = arith.addi %wbase, %c2 : index
      %w2 = memref.load %weight[%wi2] : memref<8640xf32>
      %sum0_2 = math.fma %t0_2, %w2, %sum0_1 : f32
      %sum1_2 = math.fma %t0_3, %w2, %sum1_1 : f32
      %y1p = arith.addi %sy, %c1 : index
      %y1lo = arith.cmpi uge, %y1p, %c1 : index
      %y1hi = arith.cmpi ult, %y1p, %c8 : index
      %y1ok = arith.andi %y1lo, %y1hi : i1
      %y1shift = arith.addi %y1p, %c6 : index
      %y1 = arith.remui %y1shift, %c7 : index
      %row1 = arith.muli %y1, %c7 : index
      %t1_0ok = arith.andi %y1ok, %x0ok : i1
      %t1_0xy = arith.addi %row1, %x0 : index
      %t1_0site = arith.muli %t1_0xy, %c960 : index
      %t1_0base = arith.addi %image, %t1_0site : index
      %t1_0packet = arith.addi %t1_0base, %chanbase : index
      %t1_0addr = arith.addi %t1_0packet, %lane : index
      %t1_0raw = memref.load %input[%t1_0addr] : memref<470400xf32>
      %t1_0 = arith.select %t1_0ok, %t1_0raw, %f00000000 : f32
      %t1_1ok = arith.andi %y1ok, %x1ok : i1
      %t1_1xy = arith.addi %row1, %x1 : index
      %t1_1site = arith.muli %t1_1xy, %c960 : index
      %t1_1base = arith.addi %image, %t1_1site : index
      %t1_1packet = arith.addi %t1_1base, %chanbase : index
      %t1_1addr = arith.addi %t1_1packet, %lane : index
      %t1_1raw = memref.load %input[%t1_1addr] : memref<470400xf32>
      %t1_1 = arith.select %t1_1ok, %t1_1raw, %f00000000 : f32
      %t1_2ok = arith.andi %y1ok, %x2ok : i1
      %t1_2xy = arith.addi %row1, %x2 : index
      %t1_2site = arith.muli %t1_2xy, %c960 : index
      %t1_2base = arith.addi %image, %t1_2site : index
      %t1_2packet = arith.addi %t1_2base, %chanbase : index
      %t1_2addr = arith.addi %t1_2packet, %lane : index
      %t1_2raw = memref.load %input[%t1_2addr] : memref<470400xf32>
      %t1_2 = arith.select %t1_2ok, %t1_2raw, %f00000000 : f32
      %t1_3ok = arith.andi %y1ok, %x3ok : i1
      %t1_3xy = arith.addi %row1, %x3 : index
      %t1_3site = arith.muli %t1_3xy, %c960 : index
      %t1_3base = arith.addi %image, %t1_3site : index
      %t1_3packet = arith.addi %t1_3base, %chanbase : index
      %t1_3addr = arith.addi %t1_3packet, %lane : index
      %t1_3raw = memref.load %input[%t1_3addr] : memref<470400xf32>
      %t1_3 = arith.select %t1_3ok, %t1_3raw, %f00000000 : f32
      %wi3 = arith.addi %wbase, %c3 : index
      %w3 = memref.load %weight[%wi3] : memref<8640xf32>
      %sum0_3 = math.fma %t1_0, %w3, %sum0_2 : f32
      %sum1_3 = math.fma %t1_1, %w3, %sum1_2 : f32
      %wi4 = arith.addi %wbase, %c4 : index
      %w4 = memref.load %weight[%wi4] : memref<8640xf32>
      %sum0_4 = math.fma %t1_1, %w4, %sum0_3 : f32
      %sum1_4 = math.fma %t1_2, %w4, %sum1_3 : f32
      %wi5 = arith.addi %wbase, %c5 : index
      %w5 = memref.load %weight[%wi5] : memref<8640xf32>
      %sum0_5 = math.fma %t1_2, %w5, %sum0_4 : f32
      %sum1_5 = math.fma %t1_3, %w5, %sum1_4 : f32
      %y2p = arith.addi %sy, %c2 : index
      %y2lo = arith.cmpi uge, %y2p, %c1 : index
      %y2hi = arith.cmpi ult, %y2p, %c8 : index
      %y2ok = arith.andi %y2lo, %y2hi : i1
      %y2shift = arith.addi %y2p, %c6 : index
      %y2 = arith.remui %y2shift, %c7 : index
      %row2 = arith.muli %y2, %c7 : index
      %t2_0ok = arith.andi %y2ok, %x0ok : i1
      %t2_0xy = arith.addi %row2, %x0 : index
      %t2_0site = arith.muli %t2_0xy, %c960 : index
      %t2_0base = arith.addi %image, %t2_0site : index
      %t2_0packet = arith.addi %t2_0base, %chanbase : index
      %t2_0addr = arith.addi %t2_0packet, %lane : index
      %t2_0raw = memref.load %input[%t2_0addr] : memref<470400xf32>
      %t2_0 = arith.select %t2_0ok, %t2_0raw, %f00000000 : f32
      %t2_1ok = arith.andi %y2ok, %x1ok : i1
      %t2_1xy = arith.addi %row2, %x1 : index
      %t2_1site = arith.muli %t2_1xy, %c960 : index
      %t2_1base = arith.addi %image, %t2_1site : index
      %t2_1packet = arith.addi %t2_1base, %chanbase : index
      %t2_1addr = arith.addi %t2_1packet, %lane : index
      %t2_1raw = memref.load %input[%t2_1addr] : memref<470400xf32>
      %t2_1 = arith.select %t2_1ok, %t2_1raw, %f00000000 : f32
      %t2_2ok = arith.andi %y2ok, %x2ok : i1
      %t2_2xy = arith.addi %row2, %x2 : index
      %t2_2site = arith.muli %t2_2xy, %c960 : index
      %t2_2base = arith.addi %image, %t2_2site : index
      %t2_2packet = arith.addi %t2_2base, %chanbase : index
      %t2_2addr = arith.addi %t2_2packet, %lane : index
      %t2_2raw = memref.load %input[%t2_2addr] : memref<470400xf32>
      %t2_2 = arith.select %t2_2ok, %t2_2raw, %f00000000 : f32
      %t2_3ok = arith.andi %y2ok, %x3ok : i1
      %t2_3xy = arith.addi %row2, %x3 : index
      %t2_3site = arith.muli %t2_3xy, %c960 : index
      %t2_3base = arith.addi %image, %t2_3site : index
      %t2_3packet = arith.addi %t2_3base, %chanbase : index
      %t2_3addr = arith.addi %t2_3packet, %lane : index
      %t2_3raw = memref.load %input[%t2_3addr] : memref<470400xf32>
      %t2_3 = arith.select %t2_3ok, %t2_3raw, %f00000000 : f32
      %wi6 = arith.addi %wbase, %c6 : index
      %w6 = memref.load %weight[%wi6] : memref<8640xf32>
      %sum0_6 = math.fma %t2_0, %w6, %sum0_5 : f32
      %sum1_6 = math.fma %t2_1, %w6, %sum1_5 : f32
      %wi7 = arith.addi %wbase, %c7 : index
      %w7 = memref.load %weight[%wi7] : memref<8640xf32>
      %sum0_7 = math.fma %t2_1, %w7, %sum0_6 : f32
      %sum1_7 = math.fma %t2_2, %w7, %sum1_6 : f32
      %wi8 = arith.addi %wbase, %c8 : index
      %w8 = memref.load %weight[%wi8] : memref<8640xf32>
      %sum0_8 = math.fma %t2_2, %w8, %sum0_7 : f32
      %sum1_8 = math.fma %t2_3, %w8, %sum1_7 : f32
      memref.store %sum0_8, %even[%i] : memref<268800xf32>
      memref.store %sum1_8, %odd[%i] : memref<268800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack_pairs_nhwc_8(%even: memref<268800xf32>, %odd: memref<268800xf32>, %out: memref<470400xf32>, %total: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c4 = arith.constant 4 : index
    %c960 = arith.constant 960 : index
    %c2 = arith.constant 2 : index
    %c240 = arith.constant 240 : index
    scf.for %i = %zero to %total step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c240 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c240 : index
      %x = arith.remui %pix, %c7 : index
      %row = arith.divui %pix, %c7 : index
      %rowbase = arith.muli %row, %c4 : index
      %pair = arith.divui %x, %c2 : index
      %site = arith.addi %rowbase, %pair : index
      %base = arith.muli %site, %c960 : index
      %pbase = arith.addi %base, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %side = arith.remui %x, %c2 : index
      %left = arith.cmpi eq, %side, %zero : index
      %a = memref.load %even[%addr] : memref<268800xf32>
      %b = memref.load %odd[%addr] : memref<268800xf32>
      %value = arith.select %left, %a, %b : f32
      memref.store %value, %out[%i] : memref<470400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<470400xf32>, %b: memref<153600xf32>, %c: memref<470400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 960 : index
    %n = arith.constant 160 : index
    %pb = arith.constant 960 : index
    %rb = arith.constant 490 : index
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
          %av = memref.load %a[%a_index] : memref<470400xf32>
          %bv = memref.load %b[%b_index] : memref<153600xf32>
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
        memref.store %dot, %c[%c_index] : memref<470400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_6(%a: memref<470400xf32>, %b: memref<307200xf32>, %c: memref<940800xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 960 : index
    %n = arith.constant 320 : index
    %pb = arith.constant 960 : index
    %rb = arith.constant 490 : index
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
          %av = memref.load %a[%a_index] : memref<470400xf32>
          %bv = memref.load %b[%b_index] : memref<307200xf32>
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
        memref.store %dot, %c[%c_index] : memref<940800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_7(%w: memref<940800xf32>, %out: memref<156800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c156800 = arith.constant 156800 : index
    %c313600 = arith.constant 313600 : index
    %c470400 = arith.constant 470400 : index
    %c627200 = arith.constant 627200 : index
    %c784000 = arith.constant 784000 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<940800xf32>
      %q1 = arith.addi %i, %c156800 : index
      %v1 = memref.load %w[%q1] : memref<940800xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c313600 : index
      %v2 = memref.load %w[%q2] : memref<940800xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c470400 : index
      %v3 = memref.load %w[%q3] : memref<940800xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c627200 : index
      %v4 = memref.load %w[%q4] : memref<940800xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c784000 : index
      %v5 = memref.load %w[%q5] : memref<940800xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<156800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_7(%x: memref<156800xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %variance: memref<320xf32>, %running_mean: memref<320xf32>, %running_var: memref<320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 15680 : index
    %channels = arith.constant 320 : index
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
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<156800xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<156800xf32>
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

  func.func @bn_apply_17(%x: memref<156800xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %weight: memref<320xf32>, %bias: memref<320xf32>, %y: memref<156800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 320 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<156800xf32>
      %mean = memref.load %save_mean[%channel] : memref<320xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<320xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<320xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<320xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<156800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_7(%a: memref<156800xf32>, %b: memref<409600xf32>, %c: memref<1254400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 320 : index
    %n = arith.constant 1280 : index
    %pb = arith.constant 320 : index
    %rb = arith.constant 490 : index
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
          %av = memref.load %a[%a_index] : memref<156800xf32>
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
        memref.store %dot, %c[%c_index] : memref<1254400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_8(%w: memref<1254400xf32>, %out: memref<627200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c627200 = arith.constant 627200 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1254400xf32>
      %q1 = arith.addi %i, %c627200 : index
      %v1 = memref.load %w[%q1] : memref<1254400xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<627200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_8(%x: memref<627200xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %variance: memref<1280xf32>, %running_mean: memref<1280xf32>, %running_var: memref<1280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 62720 : index
    %channels = arith.constant 1280 : index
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
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<627200xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<627200xf32>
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

  func.func @bn_apply_18(%x: memref<627200xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %weight: memref<1280xf32>, %bias: memref<1280xf32>, %y: memref<627200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 1280 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<627200xf32>
      %mean = memref.load %save_mean[%channel] : memref<1280xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1280xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1280xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1280xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<627200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<627200xf32>, %dst: memref<627200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 49 : index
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
      %v = memref.load %src[%s_idx] : memref<627200xf32>
      memref.store %v, %dst[%i] : memref<627200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<627200xf32>, %output: memref<12800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 7 : index
    %width = arith.constant 7 : index
    %plane = arith.constant 49 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1280 : index
    %outer_pitch = arith.constant 62720 : index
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
          %loaded = memref.load %input[%address] : memref<627200xf32>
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
    %steps = arith.constant 10 : index
    %step_pitch = arith.constant 128 : index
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
          %xv0 = memref.load %x[%xi0] : memref<12800xf32>
          %wv0 = memref.load %w[%wi0] : memref<1280000xf32>
          %sum0 = math.fma %xv0, %wv0, %acc0 : f32
          %xi1 = arith.addi %x_step, %column1 : index
          %wi1 = arith.addi %w_step, %column1 : index
          %xv1 = memref.load %x[%xi1] : memref<12800xf32>
          %wv1 = memref.load %w[%wi1] : memref<1280000xf32>
          %sum1 = math.fma %xv1, %wv1, %sum0 : f32
          %xi2 = arith.addi %x_step, %column2 : index
          %wi2 = arith.addi %w_step, %column2 : index
          %xv2 = memref.load %x[%xi2] : memref<12800xf32>
          %wv2 = memref.load %w[%wi2] : memref<1280000xf32>
          %sum2 = math.fma %xv2, %wv2, %sum1 : f32
          %xi3 = arith.addi %x_step, %column3 : index
          %wi3 = arith.addi %w_step, %column3 : index
          %xv3 = memref.load %x[%xi3] : memref<12800xf32>
          %wv3 = memref.load %w[%wi3] : memref<1280000xf32>
          %sum3 = math.fma %xv3, %wv3, %sum2 : f32
          %first0 = arith.cmpi eq, %column0, %zero : index
          %bsel0 = arith.select %first0, %bv, %initial : f32
          %xi4 = arith.addi %x_step, %column4 : index
          %wi4 = arith.addi %w_step, %column4 : index
          %xv4 = memref.load %x[%xi4] : memref<12800xf32>
          %wv4 = memref.load %w[%wi4] : memref<1280000xf32>
          %sum4 = math.fma %xv4, %wv4, %acc1 : f32
          %xi5 = arith.addi %x_step, %column5 : index
          %wi5 = arith.addi %w_step, %column5 : index
          %xv5 = memref.load %x[%xi5] : memref<12800xf32>
          %wv5 = memref.load %w[%wi5] : memref<1280000xf32>
          %sum5 = math.fma %xv5, %wv5, %sum4 : f32
          %xi6 = arith.addi %x_step, %column6 : index
          %wi6 = arith.addi %w_step, %column6 : index
          %xv6 = memref.load %x[%xi6] : memref<12800xf32>
          %wv6 = memref.load %w[%wi6] : memref<1280000xf32>
          %sum6 = math.fma %xv6, %wv6, %sum5 : f32
          %xi7 = arith.addi %x_step, %column7 : index
          %wi7 = arith.addi %w_step, %column7 : index
          %xv7 = memref.load %x[%xi7] : memref<12800xf32>
          %wv7 = memref.load %w[%wi7] : memref<1280000xf32>
          %sum7 = math.fma %xv7, %wv7, %sum6 : f32
          %first1 = arith.cmpi eq, %column4, %zero : index
          %bsel1 = arith.select %first1, %bv, %initial : f32
          %xi8 = arith.addi %x_step, %column8 : index
          %wi8 = arith.addi %w_step, %column8 : index
          %xv8 = memref.load %x[%xi8] : memref<12800xf32>
          %wv8 = memref.load %w[%wi8] : memref<1280000xf32>
          %sum8 = math.fma %xv8, %wv8, %acc2 : f32
          %xi9 = arith.addi %x_step, %column9 : index
          %wi9 = arith.addi %w_step, %column9 : index
          %xv9 = memref.load %x[%xi9] : memref<12800xf32>
          %wv9 = memref.load %w[%wi9] : memref<1280000xf32>
          %sum9 = math.fma %xv9, %wv9, %sum8 : f32
          %xi10 = arith.addi %x_step, %column10 : index
          %wi10 = arith.addi %w_step, %column10 : index
          %xv10 = memref.load %x[%xi10] : memref<12800xf32>
          %wv10 = memref.load %w[%wi10] : memref<1280000xf32>
          %sum10 = math.fma %xv10, %wv10, %sum9 : f32
          %xi11 = arith.addi %x_step, %column11 : index
          %wi11 = arith.addi %w_step, %column11 : index
          %xv11 = memref.load %x[%xi11] : memref<12800xf32>
          %wv11 = memref.load %w[%wi11] : memref<1280000xf32>
          %sum11 = math.fma %xv11, %wv11, %sum10 : f32
          %first2 = arith.cmpi eq, %column8, %zero : index
          %bsel2 = arith.select %first2, %bv, %initial : f32
          %xi12 = arith.addi %x_step, %column12 : index
          %wi12 = arith.addi %w_step, %column12 : index
          %xv12 = memref.load %x[%xi12] : memref<12800xf32>
          %wv12 = memref.load %w[%wi12] : memref<1280000xf32>
          %sum12 = math.fma %xv12, %wv12, %acc3 : f32
          %xi13 = arith.addi %x_step, %column13 : index
          %wi13 = arith.addi %w_step, %column13 : index
          %xv13 = memref.load %x[%xi13] : memref<12800xf32>
          %wv13 = memref.load %w[%wi13] : memref<1280000xf32>
          %sum13 = math.fma %xv13, %wv13, %sum12 : f32
          %xi14 = arith.addi %x_step, %column14 : index
          %wi14 = arith.addi %w_step, %column14 : index
          %xv14 = memref.load %x[%xi14] : memref<12800xf32>
          %wv14 = memref.load %w[%wi14] : memref<1280000xf32>
          %sum14 = math.fma %xv14, %wv14, %sum13 : f32
          %xi15 = arith.addi %x_step, %column15 : index
          %wi15 = arith.addi %w_step, %column15 : index
          %xv15 = memref.load %x[%xi15] : memref<12800xf32>
          %wv15 = memref.load %w[%wi15] : memref<1280000xf32>
          %sum15 = math.fma %xv15, %wv15, %sum14 : f32
          %first3 = arith.cmpi eq, %column12, %zero : index
          %bsel3 = arith.select %first3, %bv, %initial : f32
          %xi16 = arith.addi %x_step, %column16 : index
          %wi16 = arith.addi %w_step, %column16 : index
          %xv16 = memref.load %x[%xi16] : memref<12800xf32>
          %wv16 = memref.load %w[%wi16] : memref<1280000xf32>
          %sum16 = math.fma %xv16, %wv16, %acc4 : f32
          %xi17 = arith.addi %x_step, %column17 : index
          %wi17 = arith.addi %w_step, %column17 : index
          %xv17 = memref.load %x[%xi17] : memref<12800xf32>
          %wv17 = memref.load %w[%wi17] : memref<1280000xf32>
          %sum17 = math.fma %xv17, %wv17, %sum16 : f32
          %xi18 = arith.addi %x_step, %column18 : index
          %wi18 = arith.addi %w_step, %column18 : index
          %xv18 = memref.load %x[%xi18] : memref<12800xf32>
          %wv18 = memref.load %w[%wi18] : memref<1280000xf32>
          %sum18 = math.fma %xv18, %wv18, %sum17 : f32
          %xi19 = arith.addi %x_step, %column19 : index
          %wi19 = arith.addi %w_step, %column19 : index
          %xv19 = memref.load %x[%xi19] : memref<12800xf32>
          %wv19 = memref.load %w[%wi19] : memref<1280000xf32>
          %sum19 = math.fma %xv19, %wv19, %sum18 : f32
          %first4 = arith.cmpi eq, %column16, %zero : index
          %bsel4 = arith.select %first4, %bv, %initial : f32
          %xi20 = arith.addi %x_step, %column20 : index
          %wi20 = arith.addi %w_step, %column20 : index
          %xv20 = memref.load %x[%xi20] : memref<12800xf32>
          %wv20 = memref.load %w[%wi20] : memref<1280000xf32>
          %sum20 = math.fma %xv20, %wv20, %acc5 : f32
          %xi21 = arith.addi %x_step, %column21 : index
          %wi21 = arith.addi %w_step, %column21 : index
          %xv21 = memref.load %x[%xi21] : memref<12800xf32>
          %wv21 = memref.load %w[%wi21] : memref<1280000xf32>
          %sum21 = math.fma %xv21, %wv21, %sum20 : f32
          %xi22 = arith.addi %x_step, %column22 : index
          %wi22 = arith.addi %w_step, %column22 : index
          %xv22 = memref.load %x[%xi22] : memref<12800xf32>
          %wv22 = memref.load %w[%wi22] : memref<1280000xf32>
          %sum22 = math.fma %xv22, %wv22, %sum21 : f32
          %xi23 = arith.addi %x_step, %column23 : index
          %wi23 = arith.addi %w_step, %column23 : index
          %xv23 = memref.load %x[%xi23] : memref<12800xf32>
          %wv23 = memref.load %w[%wi23] : memref<1280000xf32>
          %sum23 = math.fma %xv23, %wv23, %sum22 : f32
          %first5 = arith.cmpi eq, %column20, %zero : index
          %bsel5 = arith.select %first5, %bv, %initial : f32
          %xi24 = arith.addi %x_step, %column24 : index
          %wi24 = arith.addi %w_step, %column24 : index
          %xv24 = memref.load %x[%xi24] : memref<12800xf32>
          %wv24 = memref.load %w[%wi24] : memref<1280000xf32>
          %sum24 = math.fma %xv24, %wv24, %acc6 : f32
          %xi25 = arith.addi %x_step, %column25 : index
          %wi25 = arith.addi %w_step, %column25 : index
          %xv25 = memref.load %x[%xi25] : memref<12800xf32>
          %wv25 = memref.load %w[%wi25] : memref<1280000xf32>
          %sum25 = math.fma %xv25, %wv25, %sum24 : f32
          %xi26 = arith.addi %x_step, %column26 : index
          %wi26 = arith.addi %w_step, %column26 : index
          %xv26 = memref.load %x[%xi26] : memref<12800xf32>
          %wv26 = memref.load %w[%wi26] : memref<1280000xf32>
          %sum26 = math.fma %xv26, %wv26, %sum25 : f32
          %xi27 = arith.addi %x_step, %column27 : index
          %wi27 = arith.addi %w_step, %column27 : index
          %xv27 = memref.load %x[%xi27] : memref<12800xf32>
          %wv27 = memref.load %w[%wi27] : memref<1280000xf32>
          %sum27 = math.fma %xv27, %wv27, %sum26 : f32
          %first6 = arith.cmpi eq, %column24, %zero : index
          %bsel6 = arith.select %first6, %bv, %initial : f32
          %xi28 = arith.addi %x_step, %column28 : index
          %wi28 = arith.addi %w_step, %column28 : index
          %xv28 = memref.load %x[%xi28] : memref<12800xf32>
          %wv28 = memref.load %w[%wi28] : memref<1280000xf32>
          %sum28 = math.fma %xv28, %wv28, %acc7 : f32
          %xi29 = arith.addi %x_step, %column29 : index
          %wi29 = arith.addi %w_step, %column29 : index
          %xv29 = memref.load %x[%xi29] : memref<12800xf32>
          %wv29 = memref.load %w[%wi29] : memref<1280000xf32>
          %sum29 = math.fma %xv29, %wv29, %sum28 : f32
          %xi30 = arith.addi %x_step, %column30 : index
          %wi30 = arith.addi %w_step, %column30 : index
          %xv30 = memref.load %x[%xi30] : memref<12800xf32>
          %wv30 = memref.load %w[%wi30] : memref<1280000xf32>
          %sum30 = math.fma %xv30, %wv30, %sum29 : f32
          %xi31 = arith.addi %x_step, %column31 : index
          %wi31 = arith.addi %w_step, %column31 : index
          %xv31 = memref.load %x[%xi31] : memref<12800xf32>
          %wv31 = memref.load %w[%wi31] : memref<1280000xf32>
          %sum31 = math.fma %xv31, %wv31, %sum30 : f32
          %first7 = arith.cmpi eq, %column28, %zero : index
          %bsel7 = arith.select %first7, %bv, %initial : f32
          %xi32 = arith.addi %x_step, %column32 : index
          %wi32 = arith.addi %w_step, %column32 : index
          %xv32 = memref.load %x[%xi32] : memref<12800xf32>
          %wv32 = memref.load %w[%wi32] : memref<1280000xf32>
          %sum32 = math.fma %xv32, %wv32, %acc8 : f32
          %xi33 = arith.addi %x_step, %column33 : index
          %wi33 = arith.addi %w_step, %column33 : index
          %xv33 = memref.load %x[%xi33] : memref<12800xf32>
          %wv33 = memref.load %w[%wi33] : memref<1280000xf32>
          %sum33 = math.fma %xv33, %wv33, %sum32 : f32
          %xi34 = arith.addi %x_step, %column34 : index
          %wi34 = arith.addi %w_step, %column34 : index
          %xv34 = memref.load %x[%xi34] : memref<12800xf32>
          %wv34 = memref.load %w[%wi34] : memref<1280000xf32>
          %sum34 = math.fma %xv34, %wv34, %sum33 : f32
          %xi35 = arith.addi %x_step, %column35 : index
          %wi35 = arith.addi %w_step, %column35 : index
          %xv35 = memref.load %x[%xi35] : memref<12800xf32>
          %wv35 = memref.load %w[%wi35] : memref<1280000xf32>
          %sum35 = math.fma %xv35, %wv35, %sum34 : f32
          %first8 = arith.cmpi eq, %column32, %zero : index
          %bsel8 = arith.select %first8, %bv, %initial : f32
          %xi36 = arith.addi %x_step, %column36 : index
          %wi36 = arith.addi %w_step, %column36 : index
          %xv36 = memref.load %x[%xi36] : memref<12800xf32>
          %wv36 = memref.load %w[%wi36] : memref<1280000xf32>
          %sum36 = math.fma %xv36, %wv36, %acc9 : f32
          %xi37 = arith.addi %x_step, %column37 : index
          %wi37 = arith.addi %w_step, %column37 : index
          %xv37 = memref.load %x[%xi37] : memref<12800xf32>
          %wv37 = memref.load %w[%wi37] : memref<1280000xf32>
          %sum37 = math.fma %xv37, %wv37, %sum36 : f32
          %xi38 = arith.addi %x_step, %column38 : index
          %wi38 = arith.addi %w_step, %column38 : index
          %xv38 = memref.load %x[%xi38] : memref<12800xf32>
          %wv38 = memref.load %w[%wi38] : memref<1280000xf32>
          %sum38 = math.fma %xv38, %wv38, %sum37 : f32
          %xi39 = arith.addi %x_step, %column39 : index
          %wi39 = arith.addi %w_step, %column39 : index
          %xv39 = memref.load %x[%xi39] : memref<12800xf32>
          %wv39 = memref.load %w[%wi39] : memref<1280000xf32>
          %sum39 = math.fma %xv39, %wv39, %sum38 : f32
          %first9 = arith.cmpi eq, %column36, %zero : index
          %bsel9 = arith.select %first9, %bv, %initial : f32
          %xi40 = arith.addi %x_step, %column40 : index
          %wi40 = arith.addi %w_step, %column40 : index
          %xv40 = memref.load %x[%xi40] : memref<12800xf32>
          %wv40 = memref.load %w[%wi40] : memref<1280000xf32>
          %sum40 = math.fma %xv40, %wv40, %acc10 : f32
          %xi41 = arith.addi %x_step, %column41 : index
          %wi41 = arith.addi %w_step, %column41 : index
          %xv41 = memref.load %x[%xi41] : memref<12800xf32>
          %wv41 = memref.load %w[%wi41] : memref<1280000xf32>
          %sum41 = math.fma %xv41, %wv41, %sum40 : f32
          %xi42 = arith.addi %x_step, %column42 : index
          %wi42 = arith.addi %w_step, %column42 : index
          %xv42 = memref.load %x[%xi42] : memref<12800xf32>
          %wv42 = memref.load %w[%wi42] : memref<1280000xf32>
          %sum42 = math.fma %xv42, %wv42, %sum41 : f32
          %xi43 = arith.addi %x_step, %column43 : index
          %wi43 = arith.addi %w_step, %column43 : index
          %xv43 = memref.load %x[%xi43] : memref<12800xf32>
          %wv43 = memref.load %w[%wi43] : memref<1280000xf32>
          %sum43 = math.fma %xv43, %wv43, %sum42 : f32
          %first10 = arith.cmpi eq, %column40, %zero : index
          %bsel10 = arith.select %first10, %bv, %initial : f32
          %xi44 = arith.addi %x_step, %column44 : index
          %wi44 = arith.addi %w_step, %column44 : index
          %xv44 = memref.load %x[%xi44] : memref<12800xf32>
          %wv44 = memref.load %w[%wi44] : memref<1280000xf32>
          %sum44 = math.fma %xv44, %wv44, %acc11 : f32
          %xi45 = arith.addi %x_step, %column45 : index
          %wi45 = arith.addi %w_step, %column45 : index
          %xv45 = memref.load %x[%xi45] : memref<12800xf32>
          %wv45 = memref.load %w[%wi45] : memref<1280000xf32>
          %sum45 = math.fma %xv45, %wv45, %sum44 : f32
          %xi46 = arith.addi %x_step, %column46 : index
          %wi46 = arith.addi %w_step, %column46 : index
          %xv46 = memref.load %x[%xi46] : memref<12800xf32>
          %wv46 = memref.load %w[%wi46] : memref<1280000xf32>
          %sum46 = math.fma %xv46, %wv46, %sum45 : f32
          %xi47 = arith.addi %x_step, %column47 : index
          %wi47 = arith.addi %w_step, %column47 : index
          %xv47 = memref.load %x[%xi47] : memref<12800xf32>
          %wv47 = memref.load %w[%wi47] : memref<1280000xf32>
          %sum47 = math.fma %xv47, %wv47, %sum46 : f32
          %first11 = arith.cmpi eq, %column44, %zero : index
          %bsel11 = arith.select %first11, %bv, %initial : f32
          %xi48 = arith.addi %x_step, %column48 : index
          %wi48 = arith.addi %w_step, %column48 : index
          %xv48 = memref.load %x[%xi48] : memref<12800xf32>
          %wv48 = memref.load %w[%wi48] : memref<1280000xf32>
          %sum48 = math.fma %xv48, %wv48, %acc12 : f32
          %xi49 = arith.addi %x_step, %column49 : index
          %wi49 = arith.addi %w_step, %column49 : index
          %xv49 = memref.load %x[%xi49] : memref<12800xf32>
          %wv49 = memref.load %w[%wi49] : memref<1280000xf32>
          %sum49 = math.fma %xv49, %wv49, %sum48 : f32
          %xi50 = arith.addi %x_step, %column50 : index
          %wi50 = arith.addi %w_step, %column50 : index
          %xv50 = memref.load %x[%xi50] : memref<12800xf32>
          %wv50 = memref.load %w[%wi50] : memref<1280000xf32>
          %sum50 = math.fma %xv50, %wv50, %sum49 : f32
          %xi51 = arith.addi %x_step, %column51 : index
          %wi51 = arith.addi %w_step, %column51 : index
          %xv51 = memref.load %x[%xi51] : memref<12800xf32>
          %wv51 = memref.load %w[%wi51] : memref<1280000xf32>
          %sum51 = math.fma %xv51, %wv51, %sum50 : f32
          %first12 = arith.cmpi eq, %column48, %zero : index
          %bsel12 = arith.select %first12, %bv, %initial : f32
          %xi52 = arith.addi %x_step, %column52 : index
          %wi52 = arith.addi %w_step, %column52 : index
          %xv52 = memref.load %x[%xi52] : memref<12800xf32>
          %wv52 = memref.load %w[%wi52] : memref<1280000xf32>
          %sum52 = math.fma %xv52, %wv52, %acc13 : f32
          %xi53 = arith.addi %x_step, %column53 : index
          %wi53 = arith.addi %w_step, %column53 : index
          %xv53 = memref.load %x[%xi53] : memref<12800xf32>
          %wv53 = memref.load %w[%wi53] : memref<1280000xf32>
          %sum53 = math.fma %xv53, %wv53, %sum52 : f32
          %xi54 = arith.addi %x_step, %column54 : index
          %wi54 = arith.addi %w_step, %column54 : index
          %xv54 = memref.load %x[%xi54] : memref<12800xf32>
          %wv54 = memref.load %w[%wi54] : memref<1280000xf32>
          %sum54 = math.fma %xv54, %wv54, %sum53 : f32
          %xi55 = arith.addi %x_step, %column55 : index
          %wi55 = arith.addi %w_step, %column55 : index
          %xv55 = memref.load %x[%xi55] : memref<12800xf32>
          %wv55 = memref.load %w[%wi55] : memref<1280000xf32>
          %sum55 = math.fma %xv55, %wv55, %sum54 : f32
          %first13 = arith.cmpi eq, %column52, %zero : index
          %bsel13 = arith.select %first13, %bv, %initial : f32
          %xi56 = arith.addi %x_step, %column56 : index
          %wi56 = arith.addi %w_step, %column56 : index
          %xv56 = memref.load %x[%xi56] : memref<12800xf32>
          %wv56 = memref.load %w[%wi56] : memref<1280000xf32>
          %sum56 = math.fma %xv56, %wv56, %acc14 : f32
          %xi57 = arith.addi %x_step, %column57 : index
          %wi57 = arith.addi %w_step, %column57 : index
          %xv57 = memref.load %x[%xi57] : memref<12800xf32>
          %wv57 = memref.load %w[%wi57] : memref<1280000xf32>
          %sum57 = math.fma %xv57, %wv57, %sum56 : f32
          %xi58 = arith.addi %x_step, %column58 : index
          %wi58 = arith.addi %w_step, %column58 : index
          %xv58 = memref.load %x[%xi58] : memref<12800xf32>
          %wv58 = memref.load %w[%wi58] : memref<1280000xf32>
          %sum58 = math.fma %xv58, %wv58, %sum57 : f32
          %xi59 = arith.addi %x_step, %column59 : index
          %wi59 = arith.addi %w_step, %column59 : index
          %xv59 = memref.load %x[%xi59] : memref<12800xf32>
          %wv59 = memref.load %w[%wi59] : memref<1280000xf32>
          %sum59 = math.fma %xv59, %wv59, %sum58 : f32
          %first14 = arith.cmpi eq, %column56, %zero : index
          %bsel14 = arith.select %first14, %bv, %initial : f32
          %xi60 = arith.addi %x_step, %column60 : index
          %wi60 = arith.addi %w_step, %column60 : index
          %xv60 = memref.load %x[%xi60] : memref<12800xf32>
          %wv60 = memref.load %w[%wi60] : memref<1280000xf32>
          %sum60 = math.fma %xv60, %wv60, %acc15 : f32
          %xi61 = arith.addi %x_step, %column61 : index
          %wi61 = arith.addi %w_step, %column61 : index
          %xv61 = memref.load %x[%xi61] : memref<12800xf32>
          %wv61 = memref.load %w[%wi61] : memref<1280000xf32>
          %sum61 = math.fma %xv61, %wv61, %sum60 : f32
          %xi62 = arith.addi %x_step, %column62 : index
          %wi62 = arith.addi %w_step, %column62 : index
          %xv62 = memref.load %x[%xi62] : memref<12800xf32>
          %wv62 = memref.load %w[%wi62] : memref<1280000xf32>
          %sum62 = math.fma %xv62, %wv62, %sum61 : f32
          %xi63 = arith.addi %x_step, %column63 : index
          %wi63 = arith.addi %w_step, %column63 : index
          %xv63 = memref.load %x[%xi63] : memref<12800xf32>
          %wv63 = memref.load %w[%wi63] : memref<1280000xf32>
          %sum63 = math.fma %xv63, %wv63, %sum62 : f32
          %first15 = arith.cmpi eq, %column60, %zero : index
          %bsel15 = arith.select %first15, %bv, %initial : f32
          %xi64 = arith.addi %x_step, %column64 : index
          %wi64 = arith.addi %w_step, %column64 : index
          %xv64 = memref.load %x[%xi64] : memref<12800xf32>
          %wv64 = memref.load %w[%wi64] : memref<1280000xf32>
          %sum64 = math.fma %xv64, %wv64, %acc16 : f32
          %xi65 = arith.addi %x_step, %column65 : index
          %wi65 = arith.addi %w_step, %column65 : index
          %xv65 = memref.load %x[%xi65] : memref<12800xf32>
          %wv65 = memref.load %w[%wi65] : memref<1280000xf32>
          %sum65 = math.fma %xv65, %wv65, %sum64 : f32
          %xi66 = arith.addi %x_step, %column66 : index
          %wi66 = arith.addi %w_step, %column66 : index
          %xv66 = memref.load %x[%xi66] : memref<12800xf32>
          %wv66 = memref.load %w[%wi66] : memref<1280000xf32>
          %sum66 = math.fma %xv66, %wv66, %sum65 : f32
          %xi67 = arith.addi %x_step, %column67 : index
          %wi67 = arith.addi %w_step, %column67 : index
          %xv67 = memref.load %x[%xi67] : memref<12800xf32>
          %wv67 = memref.load %w[%wi67] : memref<1280000xf32>
          %sum67 = math.fma %xv67, %wv67, %sum66 : f32
          %first16 = arith.cmpi eq, %column64, %zero : index
          %bsel16 = arith.select %first16, %bv, %initial : f32
          %xi68 = arith.addi %x_step, %column68 : index
          %wi68 = arith.addi %w_step, %column68 : index
          %xv68 = memref.load %x[%xi68] : memref<12800xf32>
          %wv68 = memref.load %w[%wi68] : memref<1280000xf32>
          %sum68 = math.fma %xv68, %wv68, %acc17 : f32
          %xi69 = arith.addi %x_step, %column69 : index
          %wi69 = arith.addi %w_step, %column69 : index
          %xv69 = memref.load %x[%xi69] : memref<12800xf32>
          %wv69 = memref.load %w[%wi69] : memref<1280000xf32>
          %sum69 = math.fma %xv69, %wv69, %sum68 : f32
          %xi70 = arith.addi %x_step, %column70 : index
          %wi70 = arith.addi %w_step, %column70 : index
          %xv70 = memref.load %x[%xi70] : memref<12800xf32>
          %wv70 = memref.load %w[%wi70] : memref<1280000xf32>
          %sum70 = math.fma %xv70, %wv70, %sum69 : f32
          %xi71 = arith.addi %x_step, %column71 : index
          %wi71 = arith.addi %w_step, %column71 : index
          %xv71 = memref.load %x[%xi71] : memref<12800xf32>
          %wv71 = memref.load %w[%wi71] : memref<1280000xf32>
          %sum71 = math.fma %xv71, %wv71, %sum70 : f32
          %first17 = arith.cmpi eq, %column68, %zero : index
          %bsel17 = arith.select %first17, %bv, %initial : f32
          %xi72 = arith.addi %x_step, %column72 : index
          %wi72 = arith.addi %w_step, %column72 : index
          %xv72 = memref.load %x[%xi72] : memref<12800xf32>
          %wv72 = memref.load %w[%wi72] : memref<1280000xf32>
          %sum72 = math.fma %xv72, %wv72, %acc18 : f32
          %xi73 = arith.addi %x_step, %column73 : index
          %wi73 = arith.addi %w_step, %column73 : index
          %xv73 = memref.load %x[%xi73] : memref<12800xf32>
          %wv73 = memref.load %w[%wi73] : memref<1280000xf32>
          %sum73 = math.fma %xv73, %wv73, %sum72 : f32
          %xi74 = arith.addi %x_step, %column74 : index
          %wi74 = arith.addi %w_step, %column74 : index
          %xv74 = memref.load %x[%xi74] : memref<12800xf32>
          %wv74 = memref.load %w[%wi74] : memref<1280000xf32>
          %sum74 = math.fma %xv74, %wv74, %sum73 : f32
          %xi75 = arith.addi %x_step, %column75 : index
          %wi75 = arith.addi %w_step, %column75 : index
          %xv75 = memref.load %x[%xi75] : memref<12800xf32>
          %wv75 = memref.load %w[%wi75] : memref<1280000xf32>
          %sum75 = math.fma %xv75, %wv75, %sum74 : f32
          %first18 = arith.cmpi eq, %column72, %zero : index
          %bsel18 = arith.select %first18, %bv, %initial : f32
          %xi76 = arith.addi %x_step, %column76 : index
          %wi76 = arith.addi %w_step, %column76 : index
          %xv76 = memref.load %x[%xi76] : memref<12800xf32>
          %wv76 = memref.load %w[%wi76] : memref<1280000xf32>
          %sum76 = math.fma %xv76, %wv76, %acc19 : f32
          %xi77 = arith.addi %x_step, %column77 : index
          %wi77 = arith.addi %w_step, %column77 : index
          %xv77 = memref.load %x[%xi77] : memref<12800xf32>
          %wv77 = memref.load %w[%wi77] : memref<1280000xf32>
          %sum77 = math.fma %xv77, %wv77, %sum76 : f32
          %xi78 = arith.addi %x_step, %column78 : index
          %wi78 = arith.addi %w_step, %column78 : index
          %xv78 = memref.load %x[%xi78] : memref<12800xf32>
          %wv78 = memref.load %w[%wi78] : memref<1280000xf32>
          %sum78 = math.fma %xv78, %wv78, %sum77 : f32
          %xi79 = arith.addi %x_step, %column79 : index
          %wi79 = arith.addi %w_step, %column79 : index
          %xv79 = memref.load %x[%xi79] : memref<12800xf32>
          %wv79 = memref.load %w[%wi79] : memref<1280000xf32>
          %sum79 = math.fma %xv79, %wv79, %sum78 : f32
          %first19 = arith.cmpi eq, %column76, %zero : index
          %bsel19 = arith.select %first19, %bv, %initial : f32
          %xi80 = arith.addi %x_step, %column80 : index
          %wi80 = arith.addi %w_step, %column80 : index
          %xv80 = memref.load %x[%xi80] : memref<12800xf32>
          %wv80 = memref.load %w[%wi80] : memref<1280000xf32>
          %sum80 = math.fma %xv80, %wv80, %acc20 : f32
          %xi81 = arith.addi %x_step, %column81 : index
          %wi81 = arith.addi %w_step, %column81 : index
          %xv81 = memref.load %x[%xi81] : memref<12800xf32>
          %wv81 = memref.load %w[%wi81] : memref<1280000xf32>
          %sum81 = math.fma %xv81, %wv81, %sum80 : f32
          %xi82 = arith.addi %x_step, %column82 : index
          %wi82 = arith.addi %w_step, %column82 : index
          %xv82 = memref.load %x[%xi82] : memref<12800xf32>
          %wv82 = memref.load %w[%wi82] : memref<1280000xf32>
          %sum82 = math.fma %xv82, %wv82, %sum81 : f32
          %xi83 = arith.addi %x_step, %column83 : index
          %wi83 = arith.addi %w_step, %column83 : index
          %xv83 = memref.load %x[%xi83] : memref<12800xf32>
          %wv83 = memref.load %w[%wi83] : memref<1280000xf32>
          %sum83 = math.fma %xv83, %wv83, %sum82 : f32
          %first20 = arith.cmpi eq, %column80, %zero : index
          %bsel20 = arith.select %first20, %bv, %initial : f32
          %xi84 = arith.addi %x_step, %column84 : index
          %wi84 = arith.addi %w_step, %column84 : index
          %xv84 = memref.load %x[%xi84] : memref<12800xf32>
          %wv84 = memref.load %w[%wi84] : memref<1280000xf32>
          %sum84 = math.fma %xv84, %wv84, %acc21 : f32
          %xi85 = arith.addi %x_step, %column85 : index
          %wi85 = arith.addi %w_step, %column85 : index
          %xv85 = memref.load %x[%xi85] : memref<12800xf32>
          %wv85 = memref.load %w[%wi85] : memref<1280000xf32>
          %sum85 = math.fma %xv85, %wv85, %sum84 : f32
          %xi86 = arith.addi %x_step, %column86 : index
          %wi86 = arith.addi %w_step, %column86 : index
          %xv86 = memref.load %x[%xi86] : memref<12800xf32>
          %wv86 = memref.load %w[%wi86] : memref<1280000xf32>
          %sum86 = math.fma %xv86, %wv86, %sum85 : f32
          %xi87 = arith.addi %x_step, %column87 : index
          %wi87 = arith.addi %w_step, %column87 : index
          %xv87 = memref.load %x[%xi87] : memref<12800xf32>
          %wv87 = memref.load %w[%wi87] : memref<1280000xf32>
          %sum87 = math.fma %xv87, %wv87, %sum86 : f32
          %first21 = arith.cmpi eq, %column84, %zero : index
          %bsel21 = arith.select %first21, %bv, %initial : f32
          %xi88 = arith.addi %x_step, %column88 : index
          %wi88 = arith.addi %w_step, %column88 : index
          %xv88 = memref.load %x[%xi88] : memref<12800xf32>
          %wv88 = memref.load %w[%wi88] : memref<1280000xf32>
          %sum88 = math.fma %xv88, %wv88, %acc22 : f32
          %xi89 = arith.addi %x_step, %column89 : index
          %wi89 = arith.addi %w_step, %column89 : index
          %xv89 = memref.load %x[%xi89] : memref<12800xf32>
          %wv89 = memref.load %w[%wi89] : memref<1280000xf32>
          %sum89 = math.fma %xv89, %wv89, %sum88 : f32
          %xi90 = arith.addi %x_step, %column90 : index
          %wi90 = arith.addi %w_step, %column90 : index
          %xv90 = memref.load %x[%xi90] : memref<12800xf32>
          %wv90 = memref.load %w[%wi90] : memref<1280000xf32>
          %sum90 = math.fma %xv90, %wv90, %sum89 : f32
          %xi91 = arith.addi %x_step, %column91 : index
          %wi91 = arith.addi %w_step, %column91 : index
          %xv91 = memref.load %x[%xi91] : memref<12800xf32>
          %wv91 = memref.load %w[%wi91] : memref<1280000xf32>
          %sum91 = math.fma %xv91, %wv91, %sum90 : f32
          %first22 = arith.cmpi eq, %column88, %zero : index
          %bsel22 = arith.select %first22, %bv, %initial : f32
          %xi92 = arith.addi %x_step, %column92 : index
          %wi92 = arith.addi %w_step, %column92 : index
          %xv92 = memref.load %x[%xi92] : memref<12800xf32>
          %wv92 = memref.load %w[%wi92] : memref<1280000xf32>
          %sum92 = math.fma %xv92, %wv92, %acc23 : f32
          %xi93 = arith.addi %x_step, %column93 : index
          %wi93 = arith.addi %w_step, %column93 : index
          %xv93 = memref.load %x[%xi93] : memref<12800xf32>
          %wv93 = memref.load %w[%wi93] : memref<1280000xf32>
          %sum93 = math.fma %xv93, %wv93, %sum92 : f32
          %xi94 = arith.addi %x_step, %column94 : index
          %wi94 = arith.addi %w_step, %column94 : index
          %xv94 = memref.load %x[%xi94] : memref<12800xf32>
          %wv94 = memref.load %w[%wi94] : memref<1280000xf32>
          %sum94 = math.fma %xv94, %wv94, %sum93 : f32
          %xi95 = arith.addi %x_step, %column95 : index
          %wi95 = arith.addi %w_step, %column95 : index
          %xv95 = memref.load %x[%xi95] : memref<12800xf32>
          %wv95 = memref.load %w[%wi95] : memref<1280000xf32>
          %sum95 = math.fma %xv95, %wv95, %sum94 : f32
          %first23 = arith.cmpi eq, %column92, %zero : index
          %bsel23 = arith.select %first23, %bv, %initial : f32
          %xi96 = arith.addi %x_step, %column96 : index
          %wi96 = arith.addi %w_step, %column96 : index
          %xv96 = memref.load %x[%xi96] : memref<12800xf32>
          %wv96 = memref.load %w[%wi96] : memref<1280000xf32>
          %sum96 = math.fma %xv96, %wv96, %acc24 : f32
          %xi97 = arith.addi %x_step, %column97 : index
          %wi97 = arith.addi %w_step, %column97 : index
          %xv97 = memref.load %x[%xi97] : memref<12800xf32>
          %wv97 = memref.load %w[%wi97] : memref<1280000xf32>
          %sum97 = math.fma %xv97, %wv97, %sum96 : f32
          %xi98 = arith.addi %x_step, %column98 : index
          %wi98 = arith.addi %w_step, %column98 : index
          %xv98 = memref.load %x[%xi98] : memref<12800xf32>
          %wv98 = memref.load %w[%wi98] : memref<1280000xf32>
          %sum98 = math.fma %xv98, %wv98, %sum97 : f32
          %xi99 = arith.addi %x_step, %column99 : index
          %wi99 = arith.addi %w_step, %column99 : index
          %xv99 = memref.load %x[%xi99] : memref<12800xf32>
          %wv99 = memref.load %w[%wi99] : memref<1280000xf32>
          %sum99 = math.fma %xv99, %wv99, %sum98 : f32
          %first24 = arith.cmpi eq, %column96, %zero : index
          %bsel24 = arith.select %first24, %bv, %initial : f32
          %xi100 = arith.addi %x_step, %column100 : index
          %wi100 = arith.addi %w_step, %column100 : index
          %xv100 = memref.load %x[%xi100] : memref<12800xf32>
          %wv100 = memref.load %w[%wi100] : memref<1280000xf32>
          %sum100 = math.fma %xv100, %wv100, %acc25 : f32
          %xi101 = arith.addi %x_step, %column101 : index
          %wi101 = arith.addi %w_step, %column101 : index
          %xv101 = memref.load %x[%xi101] : memref<12800xf32>
          %wv101 = memref.load %w[%wi101] : memref<1280000xf32>
          %sum101 = math.fma %xv101, %wv101, %sum100 : f32
          %xi102 = arith.addi %x_step, %column102 : index
          %wi102 = arith.addi %w_step, %column102 : index
          %xv102 = memref.load %x[%xi102] : memref<12800xf32>
          %wv102 = memref.load %w[%wi102] : memref<1280000xf32>
          %sum102 = math.fma %xv102, %wv102, %sum101 : f32
          %xi103 = arith.addi %x_step, %column103 : index
          %wi103 = arith.addi %w_step, %column103 : index
          %xv103 = memref.load %x[%xi103] : memref<12800xf32>
          %wv103 = memref.load %w[%wi103] : memref<1280000xf32>
          %sum103 = math.fma %xv103, %wv103, %sum102 : f32
          %first25 = arith.cmpi eq, %column100, %zero : index
          %bsel25 = arith.select %first25, %bv, %initial : f32
          %xi104 = arith.addi %x_step, %column104 : index
          %wi104 = arith.addi %w_step, %column104 : index
          %xv104 = memref.load %x[%xi104] : memref<12800xf32>
          %wv104 = memref.load %w[%wi104] : memref<1280000xf32>
          %sum104 = math.fma %xv104, %wv104, %acc26 : f32
          %xi105 = arith.addi %x_step, %column105 : index
          %wi105 = arith.addi %w_step, %column105 : index
          %xv105 = memref.load %x[%xi105] : memref<12800xf32>
          %wv105 = memref.load %w[%wi105] : memref<1280000xf32>
          %sum105 = math.fma %xv105, %wv105, %sum104 : f32
          %xi106 = arith.addi %x_step, %column106 : index
          %wi106 = arith.addi %w_step, %column106 : index
          %xv106 = memref.load %x[%xi106] : memref<12800xf32>
          %wv106 = memref.load %w[%wi106] : memref<1280000xf32>
          %sum106 = math.fma %xv106, %wv106, %sum105 : f32
          %xi107 = arith.addi %x_step, %column107 : index
          %wi107 = arith.addi %w_step, %column107 : index
          %xv107 = memref.load %x[%xi107] : memref<12800xf32>
          %wv107 = memref.load %w[%wi107] : memref<1280000xf32>
          %sum107 = math.fma %xv107, %wv107, %sum106 : f32
          %first26 = arith.cmpi eq, %column104, %zero : index
          %bsel26 = arith.select %first26, %bv, %initial : f32
          %xi108 = arith.addi %x_step, %column108 : index
          %wi108 = arith.addi %w_step, %column108 : index
          %xv108 = memref.load %x[%xi108] : memref<12800xf32>
          %wv108 = memref.load %w[%wi108] : memref<1280000xf32>
          %sum108 = math.fma %xv108, %wv108, %acc27 : f32
          %xi109 = arith.addi %x_step, %column109 : index
          %wi109 = arith.addi %w_step, %column109 : index
          %xv109 = memref.load %x[%xi109] : memref<12800xf32>
          %wv109 = memref.load %w[%wi109] : memref<1280000xf32>
          %sum109 = math.fma %xv109, %wv109, %sum108 : f32
          %xi110 = arith.addi %x_step, %column110 : index
          %wi110 = arith.addi %w_step, %column110 : index
          %xv110 = memref.load %x[%xi110] : memref<12800xf32>
          %wv110 = memref.load %w[%wi110] : memref<1280000xf32>
          %sum110 = math.fma %xv110, %wv110, %sum109 : f32
          %xi111 = arith.addi %x_step, %column111 : index
          %wi111 = arith.addi %w_step, %column111 : index
          %xv111 = memref.load %x[%xi111] : memref<12800xf32>
          %wv111 = memref.load %w[%wi111] : memref<1280000xf32>
          %sum111 = math.fma %xv111, %wv111, %sum110 : f32
          %first27 = arith.cmpi eq, %column108, %zero : index
          %bsel27 = arith.select %first27, %bv, %initial : f32
          %xi112 = arith.addi %x_step, %column112 : index
          %wi112 = arith.addi %w_step, %column112 : index
          %xv112 = memref.load %x[%xi112] : memref<12800xf32>
          %wv112 = memref.load %w[%wi112] : memref<1280000xf32>
          %sum112 = math.fma %xv112, %wv112, %acc28 : f32
          %xi113 = arith.addi %x_step, %column113 : index
          %wi113 = arith.addi %w_step, %column113 : index
          %xv113 = memref.load %x[%xi113] : memref<12800xf32>
          %wv113 = memref.load %w[%wi113] : memref<1280000xf32>
          %sum113 = math.fma %xv113, %wv113, %sum112 : f32
          %xi114 = arith.addi %x_step, %column114 : index
          %wi114 = arith.addi %w_step, %column114 : index
          %xv114 = memref.load %x[%xi114] : memref<12800xf32>
          %wv114 = memref.load %w[%wi114] : memref<1280000xf32>
          %sum114 = math.fma %xv114, %wv114, %sum113 : f32
          %xi115 = arith.addi %x_step, %column115 : index
          %wi115 = arith.addi %w_step, %column115 : index
          %xv115 = memref.load %x[%xi115] : memref<12800xf32>
          %wv115 = memref.load %w[%wi115] : memref<1280000xf32>
          %sum115 = math.fma %xv115, %wv115, %sum114 : f32
          %first28 = arith.cmpi eq, %column112, %zero : index
          %bsel28 = arith.select %first28, %bv, %initial : f32
          %xi116 = arith.addi %x_step, %column116 : index
          %wi116 = arith.addi %w_step, %column116 : index
          %xv116 = memref.load %x[%xi116] : memref<12800xf32>
          %wv116 = memref.load %w[%wi116] : memref<1280000xf32>
          %sum116 = math.fma %xv116, %wv116, %acc29 : f32
          %xi117 = arith.addi %x_step, %column117 : index
          %wi117 = arith.addi %w_step, %column117 : index
          %xv117 = memref.load %x[%xi117] : memref<12800xf32>
          %wv117 = memref.load %w[%wi117] : memref<1280000xf32>
          %sum117 = math.fma %xv117, %wv117, %sum116 : f32
          %xi118 = arith.addi %x_step, %column118 : index
          %wi118 = arith.addi %w_step, %column118 : index
          %xv118 = memref.load %x[%xi118] : memref<12800xf32>
          %wv118 = memref.load %w[%wi118] : memref<1280000xf32>
          %sum118 = math.fma %xv118, %wv118, %sum117 : f32
          %xi119 = arith.addi %x_step, %column119 : index
          %wi119 = arith.addi %w_step, %column119 : index
          %xv119 = memref.load %x[%xi119] : memref<12800xf32>
          %wv119 = memref.load %w[%wi119] : memref<1280000xf32>
          %sum119 = math.fma %xv119, %wv119, %sum118 : f32
          %first29 = arith.cmpi eq, %column116, %zero : index
          %bsel29 = arith.select %first29, %bv, %initial : f32
          %xi120 = arith.addi %x_step, %column120 : index
          %wi120 = arith.addi %w_step, %column120 : index
          %xv120 = memref.load %x[%xi120] : memref<12800xf32>
          %wv120 = memref.load %w[%wi120] : memref<1280000xf32>
          %sum120 = math.fma %xv120, %wv120, %acc30 : f32
          %xi121 = arith.addi %x_step, %column121 : index
          %wi121 = arith.addi %w_step, %column121 : index
          %xv121 = memref.load %x[%xi121] : memref<12800xf32>
          %wv121 = memref.load %w[%wi121] : memref<1280000xf32>
          %sum121 = math.fma %xv121, %wv121, %sum120 : f32
          %xi122 = arith.addi %x_step, %column122 : index
          %wi122 = arith.addi %w_step, %column122 : index
          %xv122 = memref.load %x[%xi122] : memref<12800xf32>
          %wv122 = memref.load %w[%wi122] : memref<1280000xf32>
          %sum122 = math.fma %xv122, %wv122, %sum121 : f32
          %xi123 = arith.addi %x_step, %column123 : index
          %wi123 = arith.addi %w_step, %column123 : index
          %xv123 = memref.load %x[%xi123] : memref<12800xf32>
          %wv123 = memref.load %w[%wi123] : memref<1280000xf32>
          %sum123 = math.fma %xv123, %wv123, %sum122 : f32
          %first30 = arith.cmpi eq, %column120, %zero : index
          %bsel30 = arith.select %first30, %bv, %initial : f32
          %xi124 = arith.addi %x_step, %column124 : index
          %wi124 = arith.addi %w_step, %column124 : index
          %xv124 = memref.load %x[%xi124] : memref<12800xf32>
          %wv124 = memref.load %w[%wi124] : memref<1280000xf32>
          %sum124 = math.fma %xv124, %wv124, %acc31 : f32
          %xi125 = arith.addi %x_step, %column125 : index
          %wi125 = arith.addi %w_step, %column125 : index
          %xv125 = memref.load %x[%xi125] : memref<12800xf32>
          %wv125 = memref.load %w[%wi125] : memref<1280000xf32>
          %sum125 = math.fma %xv125, %wv125, %sum124 : f32
          %xi126 = arith.addi %x_step, %column126 : index
          %wi126 = arith.addi %w_step, %column126 : index
          %xv126 = memref.load %x[%xi126] : memref<12800xf32>
          %wv126 = memref.load %w[%wi126] : memref<1280000xf32>
          %sum126 = math.fma %xv126, %wv126, %sum125 : f32
          %xi127 = arith.addi %x_step, %column127 : index
          %wi127 = arith.addi %w_step, %column127 : index
          %xv127 = memref.load %x[%xi127] : memref<12800xf32>
          %wv127 = memref.load %w[%wi127] : memref<1280000xf32>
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
