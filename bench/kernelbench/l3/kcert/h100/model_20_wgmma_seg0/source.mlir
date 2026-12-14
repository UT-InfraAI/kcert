module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s314: memref<1505280xf32>, %s0: memref<864xf32>, %s160: memref<1xi64>, %s163: memref<1xi64>, %s166: memref<1xi64>, %s169: memref<1xi64>, %s172: memref<1xi64>, %s175: memref<1xi64>, %s178: memref<1xi64>, %s181: memref<1xi64>, %s184: memref<1xi64>, %s187: memref<1xi64>, %s190: memref<1xi64>, %s193: memref<1xi64>, %s196: memref<1xi64>, %s199: memref<1xi64>, %s202: memref<1xi64>, %s205: memref<1xi64>, %s208: memref<1xi64>, %s211: memref<1xi64>, %s214: memref<1xi64>, %s217: memref<1xi64>, %s220: memref<1xi64>, %s223: memref<1xi64>, %s226: memref<1xi64>, %s229: memref<1xi64>, %s232: memref<1xi64>, %s235: memref<1xi64>, %s238: memref<1xi64>, %s241: memref<1xi64>, %s244: memref<1xi64>, %s247: memref<1xi64>, %s250: memref<1xi64>, %s253: memref<1xi64>, %s256: memref<1xi64>, %s259: memref<1xi64>, %s262: memref<1xi64>, %s265: memref<1xi64>, %s268: memref<1xi64>, %s271: memref<1xi64>, %s274: memref<1xi64>, %s277: memref<1xi64>, %s280: memref<1xi64>, %s283: memref<1xi64>, %s286: memref<1xi64>, %s289: memref<1xi64>, %s292: memref<1xi64>, %s295: memref<1xi64>, %s298: memref<1xi64>, %s301: memref<1xi64>, %s304: memref<1xi64>, %s307: memref<1xi64>, %s310: memref<1xi64>, %s313: memref<1xi64>, %s158: memref<32xf32>, %s159: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s3: memref<288xf32>, %s161: memref<32xf32>, %s162: memref<32xf32>, %s4: memref<32xf32>, %s5: memref<32xf32>, %s6: memref<512xf32>, %s164: memref<16xf32>, %s165: memref<16xf32>, %s7: memref<16xf32>, %s8: memref<16xf32>, %s327: memref<2007040xf32>, %s9: memref<1536xf32>, %s167: memref<96xf32>, %s168: memref<96xf32>, %s10: memref<96xf32>, %s11: memref<96xf32>, %s12: memref<864xf32>, %s170: memref<96xf32>, %s171: memref<96xf32>, %s13: memref<96xf32>, %s14: memref<96xf32>, %s337: memref<3010560xf32>, %s15: memref<2304xf32>, %s173: memref<24xf32>, %s174: memref<24xf32>, %s16: memref<24xf32>, %s17: memref<24xf32>, %s342: memref<752640xf32>, %s18: memref<3456xf32>, %s176: memref<144xf32>, %s177: memref<144xf32>, %s19: memref<144xf32>, %s20: memref<144xf32>, %s21: memref<1296xf32>, %s179: memref<144xf32>, %s180: memref<144xf32>, %s22: memref<144xf32>, %s23: memref<144xf32>, %s352: memref<4515840xf32>, %s24: memref<3456xf32>, %s182: memref<24xf32>, %s183: memref<24xf32>, %s25: memref<24xf32>, %s26: memref<24xf32>, %s357: memref<752640xf32>, %s27: memref<3456xf32>, %s185: memref<144xf32>, %s186: memref<144xf32>, %s28: memref<144xf32>, %s29: memref<144xf32>, %s30: memref<1296xf32>, %s188: memref<144xf32>, %s189: memref<144xf32>, %s31: memref<144xf32>, %s32: memref<144xf32>, %s367: memref<1128960xf32>, %s33: memref<4608xf32>, %s191: memref<32xf32>, %s192: memref<32xf32>, %s34: memref<32xf32>, %s35: memref<32xf32>, %s372: memref<250880xf32>, %s36: memref<6144xf32>, %s194: memref<192xf32>, %s195: memref<192xf32>, %s37: memref<192xf32>, %s38: memref<192xf32>, %s39: memref<1728xf32>, %s197: memref<192xf32>, %s198: memref<192xf32>, %s40: memref<192xf32>, %s41: memref<192xf32>, %s382: memref<1505280xf32>, %s42: memref<6144xf32>, %s200: memref<32xf32>, %s201: memref<32xf32>, %s43: memref<32xf32>, %s44: memref<32xf32>, %s387: memref<250880xf32>, %s45: memref<6144xf32>, %s203: memref<192xf32>, %s204: memref<192xf32>, %s46: memref<192xf32>, %s47: memref<192xf32>, %s48: memref<1728xf32>, %s206: memref<192xf32>, %s207: memref<192xf32>, %s49: memref<192xf32>, %s50: memref<192xf32>, %s397: memref<1505280xf32>, %s51: memref<6144xf32>, %s209: memref<32xf32>, %s210: memref<32xf32>, %s52: memref<32xf32>, %s53: memref<32xf32>, %s402: memref<250880xf32>, %s54: memref<6144xf32>, %s212: memref<192xf32>, %s213: memref<192xf32>, %s55: memref<192xf32>, %s56: memref<192xf32>, %s57: memref<1728xf32>, %s215: memref<192xf32>, %s216: memref<192xf32>, %s58: memref<192xf32>, %s59: memref<192xf32>, %s60: memref<12288xf32>, %s218: memref<64xf32>, %s219: memref<64xf32>, %s61: memref<64xf32>, %s62: memref<64xf32>, %s417: memref<125440xf32>, %s63: memref<24576xf32>, %s221: memref<384xf32>, %s222: memref<384xf32>, %s64: memref<384xf32>, %s65: memref<384xf32>, %s66: memref<3456xf32>, %s224: memref<384xf32>, %s225: memref<384xf32>, %s67: memref<384xf32>, %s68: memref<384xf32>, %s69: memref<24576xf32>, %s227: memref<64xf32>, %s228: memref<64xf32>, %s70: memref<64xf32>, %s71: memref<64xf32>, %s432: memref<125440xf32>, %s72: memref<24576xf32>, %s230: memref<384xf32>, %s231: memref<384xf32>, %s73: memref<384xf32>, %s74: memref<384xf32>, %s75: memref<3456xf32>, %s233: memref<384xf32>, %s234: memref<384xf32>, %s76: memref<384xf32>, %s77: memref<384xf32>, %s78: memref<24576xf32>, %s236: memref<64xf32>, %s237: memref<64xf32>, %s79: memref<64xf32>, %s80: memref<64xf32>, %s447: memref<125440xf32>, %s81: memref<24576xf32>, %s239: memref<384xf32>, %s240: memref<384xf32>, %s82: memref<384xf32>, %s83: memref<384xf32>, %s84: memref<3456xf32>, %s242: memref<384xf32>, %s243: memref<384xf32>, %s85: memref<384xf32>, %s86: memref<384xf32>, %s87: memref<24576xf32>, %s245: memref<64xf32>, %s246: memref<64xf32>, %s88: memref<64xf32>, %s89: memref<64xf32>, %s462: memref<125440xf32>, %s90: memref<24576xf32>, %s248: memref<384xf32>, %s249: memref<384xf32>, %s91: memref<384xf32>, %s92: memref<384xf32>, %s93: memref<3456xf32>, %s251: memref<384xf32>, %s252: memref<384xf32>, %s94: memref<384xf32>, %s95: memref<384xf32>, %s96: memref<36864xf32>, %s254: memref<96xf32>, %s255: memref<96xf32>, %s97: memref<96xf32>, %s98: memref<96xf32>, %s477: memref<188160xf32>, %s99: memref<55296xf32>, %s257: memref<576xf32>, %s258: memref<576xf32>, %s100: memref<576xf32>, %s101: memref<576xf32>, %s102: memref<5184xf32>, %s260: memref<576xf32>, %s261: memref<576xf32>, %s103: memref<576xf32>, %s104: memref<576xf32>, %s105: memref<55296xf32>, %s263: memref<96xf32>, %s264: memref<96xf32>, %s106: memref<96xf32>, %s107: memref<96xf32>, %s492: memref<188160xf32>, %s108: memref<55296xf32>, %s266: memref<576xf32>, %s267: memref<576xf32>, %s109: memref<576xf32>, %s110: memref<576xf32>, %s111: memref<5184xf32>, %s269: memref<576xf32>, %s270: memref<576xf32>, %s112: memref<576xf32>, %s113: memref<576xf32>, %s114: memref<55296xf32>, %s272: memref<96xf32>, %s273: memref<96xf32>, %s115: memref<96xf32>, %s116: memref<96xf32>, %s507: memref<188160xf32>, %s117: memref<55296xf32>, %s275: memref<576xf32>, %s276: memref<576xf32>, %s118: memref<576xf32>, %s119: memref<576xf32>, %s120: memref<5184xf32>, %s278: memref<576xf32>, %s279: memref<576xf32>, %s121: memref<576xf32>, %s122: memref<576xf32>, %s123: memref<92160xf32>, %s281: memref<160xf32>, %s282: memref<160xf32>, %s124: memref<160xf32>, %s125: memref<160xf32>, %s522: memref<78400xf32>, %s126: memref<153600xf32>, %s284: memref<960xf32>, %s285: memref<960xf32>, %s127: memref<960xf32>, %s128: memref<960xf32>, %s129: memref<8640xf32>, %s287: memref<960xf32>, %s288: memref<960xf32>, %s130: memref<960xf32>, %s131: memref<960xf32>, %ws_conv_col_491520_s163: memref<491520xf32>, %s132: memref<153600xf32>, %s290: memref<160xf32>, %s291: memref<160xf32>, %s133: memref<160xf32>, %s134: memref<160xf32>, %s537: memref<78400xf32>, %s135: memref<153600xf32>, %s293: memref<960xf32>, %s294: memref<960xf32>, %s136: memref<960xf32>, %s137: memref<960xf32>, %s138: memref<8640xf32>, %s296: memref<960xf32>, %s297: memref<960xf32>, %s139: memref<960xf32>, %s140: memref<960xf32>, %ws_conv_col_491520_s174: memref<491520xf32>, %s141: memref<153600xf32>, %s299: memref<160xf32>, %s300: memref<160xf32>, %s142: memref<160xf32>, %s143: memref<160xf32>, %s552: memref<78400xf32>, %s144: memref<153600xf32>, %s302: memref<960xf32>, %s303: memref<960xf32>, %s145: memref<960xf32>, %s146: memref<960xf32>, %s147: memref<8640xf32>, %s305: memref<960xf32>, %s306: memref<960xf32>, %s148: memref<960xf32>, %s149: memref<960xf32>, %ws_conv_col_491520_s185: memref<491520xf32>, %s150: memref<307200xf32>, %s308: memref<320xf32>, %s309: memref<320xf32>, %s151: memref<320xf32>, %s152: memref<320xf32>, %ws_conv_col_163840_s188: memref<163840xf32>, %s153: memref<409600xf32>, %s311: memref<1280xf32>, %s312: memref<1280xf32>, %s154: memref<1280xf32>, %s155: memref<1280xf32>, %s156: memref<1280000xf32>, %s576: memref<10000xf32>, %s157: memref<1000xf32>) {
    %c3386880 = arith.constant 3386880 : index
    %c125440 = arith.constant 125440 : index
    %c32 = arith.constant 32 : index
    %c27 = arith.constant 27 : index
    %c4014080 = arith.constant 4014080 : index
    %c1 = arith.constant 1 : index
    %c320 = arith.constant 320 : index
    %c5120 = arith.constant 5120 : index
    %c160 = arith.constant 160 : index
    %c12544 = arith.constant 12544 : index
    %c16 = arith.constant 16 : index
    %c2007040 = arith.constant 2007040 : index
    %c960 = arith.constant 960 : index
    %c96 = arith.constant 96 : index
    %c12042240 = arith.constant 12042240 : index
    %c3010560 = arith.constant 3010560 : index
    %c240 = arith.constant 240 : index
    %c24 = arith.constant 24 : index
    %c752640 = arith.constant 752640 : index
    %c1440 = arith.constant 1440 : index
    %c3136 = arith.constant 3136 : index
    %c144 = arith.constant 144 : index
    %c4515840 = arith.constant 4515840 : index
    %c1128960 = arith.constant 1128960 : index
    %c250880 = arith.constant 250880 : index
    %c1920 = arith.constant 1920 : index
    %c784 = arith.constant 784 : index
    %c192 = arith.constant 192 : index
    %c1505280 = arith.constant 1505280 : index
    %c376320 = arith.constant 376320 : index
    %c122880 = arith.constant 122880 : index
    %c640 = arith.constant 640 : index
    %c196 = arith.constant 196 : index
    %c64 = arith.constant 64 : index
    %c3840 = arith.constant 3840 : index
    %c384 = arith.constant 384 : index
    %c245760 = arith.constant 245760 : index
    %c188160 = arith.constant 188160 : index
    %c5760 = arith.constant 5760 : index
    %c576 = arith.constant 576 : index
    %c552960 = arith.constant 552960 : index
    %c282240 = arith.constant 282240 : index
    %c294912 = arith.constant 294912 : index
    %c2048 = arith.constant 2048 : index
    %c1600 = arith.constant 1600 : index
    %c78400 = arith.constant 78400 : index
    %c9600 = arith.constant 9600 : index
    %c470400 = arith.constant 470400 : index
    %c491520 = arith.constant 491520 : index
    %c4096 = arith.constant 4096 : index
    %c120 = arith.constant 120 : index
    %c3200 = arith.constant 3200 : index
    %c156800 = arith.constant 156800 : index
    %c163840 = arith.constant 163840 : index
    %c512 = arith.constant 512 : index
    %c1280 = arith.constant 1280 : index
    %c627200 = arith.constant 627200 : index
    %c10 = arith.constant 10 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_col_3386880_s0 = memref.alloc() : memref<3386880xf32>
    %ws_conv_part_4014080_s0 = memref.alloc() : memref<4014080xf32>
    %s315 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s318 = memref.alloc() : memref<32xf32>
    %s319 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s2 = memref.alloc() : memref<32xf32>
    %s317 = memref.alloc() : memref<4014080xf32>
    %s320 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s6 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s6 = memref.alloc() : memref<16384xf32>
    %s323 = memref.alloc() : memref<32xf32>
    %s324 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s6 = memref.alloc() : memref<32xf32>
    %s322 = memref.alloc() : memref<4014080xf32>
    %ws_conv_wrep_5120_s9 = memref.alloc() : memref<5120xf32>
    %s325 = memref.alloc() : memref<2007040xf32>
    %ws_bn_8192_a_s10 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s10 = memref.alloc() : memref<8192xf32>
    %s328 = memref.alloc() : memref<16xf32>
    %s329 = memref.alloc() : memref<16xf32>
    %ws_bn_16_var_s10 = memref.alloc() : memref<16xf32>
    %s330 = memref.alloc() : memref<12042240xf32>
    %ws_bn_49152_a_s13 = memref.alloc() : memref<49152xf32>
    %ws_bn_49152_b_s13 = memref.alloc() : memref<49152xf32>
    %s333 = memref.alloc() : memref<96xf32>
    %s334 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s13 = memref.alloc() : memref<96xf32>
    %s332 = memref.alloc() : memref<12042240xf32>
    %s335 = memref.alloc() : memref<3010560xf32>
    %ws_bn_21504_a_s17 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s17 = memref.alloc() : memref<21504xf32>
    %s338 = memref.alloc() : memref<96xf32>
    %s339 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s17 = memref.alloc() : memref<96xf32>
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
    %s350 = memref.alloc() : memref<4515840xf32>
    %ws_bn_32256_a_s28 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s28 = memref.alloc() : memref<32256xf32>
    %s353 = memref.alloc() : memref<144xf32>
    %s354 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s28 = memref.alloc() : memref<144xf32>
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
    %s365 = memref.alloc() : memref<1128960xf32>
    %ws_bn_23040_a_s39 = memref.alloc() : memref<23040xf32>
    %ws_bn_23040_b_s39 = memref.alloc() : memref<23040xf32>
    %s368 = memref.alloc() : memref<144xf32>
    %s369 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s39 = memref.alloc() : memref<144xf32>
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
    %s380 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s50 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s50 = memref.alloc() : memref<30720xf32>
    %s383 = memref.alloc() : memref<192xf32>
    %s384 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s50 = memref.alloc() : memref<192xf32>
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
    %s395 = memref.alloc() : memref<1505280xf32>
    %ws_bn_30720_a_s61 = memref.alloc() : memref<30720xf32>
    %ws_bn_30720_b_s61 = memref.alloc() : memref<30720xf32>
    %s398 = memref.alloc() : memref<192xf32>
    %s399 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s61 = memref.alloc() : memref<192xf32>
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
    %s410 = memref.alloc() : memref<376320xf32>
    %ws_bn_10752_a_s72 = memref.alloc() : memref<10752xf32>
    %ws_bn_10752_b_s72 = memref.alloc() : memref<10752xf32>
    %s413 = memref.alloc() : memref<192xf32>
    %s414 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s72 = memref.alloc() : memref<192xf32>
    %s412 = memref.alloc() : memref<376320xf32>
    %ws_conv_wrep_122880_s75 = memref.alloc() : memref<122880xf32>
    %s415 = memref.alloc() : memref<125440xf32>
    %ws_bn_3584_a_s76 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s76 = memref.alloc() : memref<3584xf32>
    %s418 = memref.alloc() : memref<64xf32>
    %s419 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s76 = memref.alloc() : memref<64xf32>
    %s420 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s79 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s79 = memref.alloc() : memref<21504xf32>
    %s423 = memref.alloc() : memref<384xf32>
    %s424 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s79 = memref.alloc() : memref<384xf32>
    %s422 = memref.alloc() : memref<752640xf32>
    %s425 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s83 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s83 = memref.alloc() : memref<21504xf32>
    %s428 = memref.alloc() : memref<384xf32>
    %s429 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s83 = memref.alloc() : memref<384xf32>
    %s427 = memref.alloc() : memref<752640xf32>
    %ws_conv_wrep_245760_s86 = memref.alloc() : memref<245760xf32>
    %s430 = memref.alloc() : memref<125440xf32>
    %ws_bn_3584_a_s87 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s87 = memref.alloc() : memref<3584xf32>
    %s433 = memref.alloc() : memref<64xf32>
    %s434 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s87 = memref.alloc() : memref<64xf32>
    %s435 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s90 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s90 = memref.alloc() : memref<21504xf32>
    %s438 = memref.alloc() : memref<384xf32>
    %s439 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s90 = memref.alloc() : memref<384xf32>
    %s437 = memref.alloc() : memref<752640xf32>
    %s440 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s94 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s94 = memref.alloc() : memref<21504xf32>
    %s443 = memref.alloc() : memref<384xf32>
    %s444 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s94 = memref.alloc() : memref<384xf32>
    %s442 = memref.alloc() : memref<752640xf32>
    %ws_conv_wrep_245760_s97 = memref.alloc() : memref<245760xf32>
    %s445 = memref.alloc() : memref<125440xf32>
    %ws_bn_3584_a_s98 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s98 = memref.alloc() : memref<3584xf32>
    %s448 = memref.alloc() : memref<64xf32>
    %s449 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s98 = memref.alloc() : memref<64xf32>
    %s450 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s101 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s101 = memref.alloc() : memref<21504xf32>
    %s453 = memref.alloc() : memref<384xf32>
    %s454 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s101 = memref.alloc() : memref<384xf32>
    %s452 = memref.alloc() : memref<752640xf32>
    %s455 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s105 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s105 = memref.alloc() : memref<21504xf32>
    %s458 = memref.alloc() : memref<384xf32>
    %s459 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s105 = memref.alloc() : memref<384xf32>
    %s457 = memref.alloc() : memref<752640xf32>
    %ws_conv_wrep_245760_s108 = memref.alloc() : memref<245760xf32>
    %s460 = memref.alloc() : memref<125440xf32>
    %ws_bn_3584_a_s109 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s109 = memref.alloc() : memref<3584xf32>
    %s463 = memref.alloc() : memref<64xf32>
    %s464 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s109 = memref.alloc() : memref<64xf32>
    %s465 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s112 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s112 = memref.alloc() : memref<21504xf32>
    %s468 = memref.alloc() : memref<384xf32>
    %s469 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s112 = memref.alloc() : memref<384xf32>
    %s467 = memref.alloc() : memref<752640xf32>
    %s470 = memref.alloc() : memref<752640xf32>
    %ws_bn_21504_a_s116 = memref.alloc() : memref<21504xf32>
    %ws_bn_21504_b_s116 = memref.alloc() : memref<21504xf32>
    %s473 = memref.alloc() : memref<384xf32>
    %s474 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s116 = memref.alloc() : memref<384xf32>
    %s472 = memref.alloc() : memref<752640xf32>
    %s475 = memref.alloc() : memref<188160xf32>
    %ws_bn_5376_a_s120 = memref.alloc() : memref<5376xf32>
    %ws_bn_5376_b_s120 = memref.alloc() : memref<5376xf32>
    %s478 = memref.alloc() : memref<96xf32>
    %s479 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s120 = memref.alloc() : memref<96xf32>
    %s480 = memref.alloc() : memref<1128960xf32>
    %ws_bn_32256_a_s123 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s123 = memref.alloc() : memref<32256xf32>
    %s483 = memref.alloc() : memref<576xf32>
    %s484 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s123 = memref.alloc() : memref<576xf32>
    %s482 = memref.alloc() : memref<1128960xf32>
    %s485 = memref.alloc() : memref<1128960xf32>
    %ws_bn_32256_a_s127 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s127 = memref.alloc() : memref<32256xf32>
    %s488 = memref.alloc() : memref<576xf32>
    %s489 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s127 = memref.alloc() : memref<576xf32>
    %s487 = memref.alloc() : memref<1128960xf32>
    %ws_conv_wrep_552960_s130 = memref.alloc() : memref<552960xf32>
    %s490 = memref.alloc() : memref<188160xf32>
    %ws_bn_5376_a_s131 = memref.alloc() : memref<5376xf32>
    %ws_bn_5376_b_s131 = memref.alloc() : memref<5376xf32>
    %s493 = memref.alloc() : memref<96xf32>
    %s494 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s131 = memref.alloc() : memref<96xf32>
    %s495 = memref.alloc() : memref<1128960xf32>
    %ws_bn_32256_a_s134 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s134 = memref.alloc() : memref<32256xf32>
    %s498 = memref.alloc() : memref<576xf32>
    %s499 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s134 = memref.alloc() : memref<576xf32>
    %s497 = memref.alloc() : memref<1128960xf32>
    %s500 = memref.alloc() : memref<1128960xf32>
    %ws_bn_32256_a_s138 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s138 = memref.alloc() : memref<32256xf32>
    %s503 = memref.alloc() : memref<576xf32>
    %s504 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s138 = memref.alloc() : memref<576xf32>
    %s502 = memref.alloc() : memref<1128960xf32>
    %ws_conv_wrep_552960_s141 = memref.alloc() : memref<552960xf32>
    %s505 = memref.alloc() : memref<188160xf32>
    %ws_bn_5376_a_s142 = memref.alloc() : memref<5376xf32>
    %ws_bn_5376_b_s142 = memref.alloc() : memref<5376xf32>
    %s508 = memref.alloc() : memref<96xf32>
    %s509 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s142 = memref.alloc() : memref<96xf32>
    %s510 = memref.alloc() : memref<1128960xf32>
    %ws_bn_32256_a_s145 = memref.alloc() : memref<32256xf32>
    %ws_bn_32256_b_s145 = memref.alloc() : memref<32256xf32>
    %s513 = memref.alloc() : memref<576xf32>
    %s514 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s145 = memref.alloc() : memref<576xf32>
    %s512 = memref.alloc() : memref<1128960xf32>
    %s515 = memref.alloc() : memref<282240xf32>
    %ws_bn_20160_a_s149 = memref.alloc() : memref<20160xf32>
    %ws_bn_20160_b_s149 = memref.alloc() : memref<20160xf32>
    %s518 = memref.alloc() : memref<576xf32>
    %s519 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s149 = memref.alloc() : memref<576xf32>
    %s517 = memref.alloc() : memref<282240xf32>
    %ws_conv_col_294912_s152 = memref.alloc() : memref<294912xf32>
    %ws_conv_part_327680_s152 = memref.alloc() : memref<327680xf32>
    %s520 = memref.alloc() : memref<78400xf32>
    %ws_bn_5600_a_s153 = memref.alloc() : memref<5600xf32>
    %ws_bn_5600_b_s153 = memref.alloc() : memref<5600xf32>
    %s523 = memref.alloc() : memref<160xf32>
    %s524 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s153 = memref.alloc() : memref<160xf32>
    %s525 = memref.alloc() : memref<470400xf32>
    %ws_bn_33600_a_s156 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s156 = memref.alloc() : memref<33600xf32>
    %s528 = memref.alloc() : memref<960xf32>
    %s529 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s156 = memref.alloc() : memref<960xf32>
    %s527 = memref.alloc() : memref<470400xf32>
    %s530 = memref.alloc() : memref<470400xf32>
    %ws_bn_33600_a_s160 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s160 = memref.alloc() : memref<33600xf32>
    %s533 = memref.alloc() : memref<960xf32>
    %s534 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s160 = memref.alloc() : memref<960xf32>
    %s532 = memref.alloc() : memref<470400xf32>
    %ws_conv_part_655360_s163 = memref.alloc() : memref<655360xf32>
    %s535 = memref.alloc() : memref<78400xf32>
    %ws_bn_5600_a_s164 = memref.alloc() : memref<5600xf32>
    %ws_bn_5600_b_s164 = memref.alloc() : memref<5600xf32>
    %s538 = memref.alloc() : memref<160xf32>
    %s539 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s164 = memref.alloc() : memref<160xf32>
    %s540 = memref.alloc() : memref<470400xf32>
    %ws_bn_33600_a_s167 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s167 = memref.alloc() : memref<33600xf32>
    %s543 = memref.alloc() : memref<960xf32>
    %s544 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s167 = memref.alloc() : memref<960xf32>
    %s542 = memref.alloc() : memref<470400xf32>
    %s545 = memref.alloc() : memref<470400xf32>
    %ws_bn_33600_a_s171 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s171 = memref.alloc() : memref<33600xf32>
    %s548 = memref.alloc() : memref<960xf32>
    %s549 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s171 = memref.alloc() : memref<960xf32>
    %s547 = memref.alloc() : memref<470400xf32>
    %ws_conv_part_655360_s174 = memref.alloc() : memref<655360xf32>
    %s550 = memref.alloc() : memref<78400xf32>
    %ws_bn_5600_a_s175 = memref.alloc() : memref<5600xf32>
    %ws_bn_5600_b_s175 = memref.alloc() : memref<5600xf32>
    %s553 = memref.alloc() : memref<160xf32>
    %s554 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s175 = memref.alloc() : memref<160xf32>
    %s555 = memref.alloc() : memref<470400xf32>
    %ws_bn_33600_a_s178 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s178 = memref.alloc() : memref<33600xf32>
    %s558 = memref.alloc() : memref<960xf32>
    %s559 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s178 = memref.alloc() : memref<960xf32>
    %s557 = memref.alloc() : memref<470400xf32>
    %s560 = memref.alloc() : memref<470400xf32>
    %ws_bn_33600_a_s182 = memref.alloc() : memref<33600xf32>
    %ws_bn_33600_b_s182 = memref.alloc() : memref<33600xf32>
    %s563 = memref.alloc() : memref<960xf32>
    %s564 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s182 = memref.alloc() : memref<960xf32>
    %s562 = memref.alloc() : memref<470400xf32>
    %ws_conv_part_655360_s185 = memref.alloc() : memref<655360xf32>
    %s565 = memref.alloc() : memref<156800xf32>
    %ws_bn_11200_a_s186 = memref.alloc() : memref<11200xf32>
    %ws_bn_11200_b_s186 = memref.alloc() : memref<11200xf32>
    %s568 = memref.alloc() : memref<320xf32>
    %s569 = memref.alloc() : memref<320xf32>
    %ws_bn_320_var_s186 = memref.alloc() : memref<320xf32>
    %s567 = memref.alloc() : memref<156800xf32>
    %ws_conv_part_655360_s188 = memref.alloc() : memref<655360xf32>
    %s570 = memref.alloc() : memref<627200xf32>
    %ws_bn_44800_a_s189 = memref.alloc() : memref<44800xf32>
    %ws_bn_44800_b_s189 = memref.alloc() : memref<44800xf32>
    %s573 = memref.alloc() : memref<1280xf32>
    %s574 = memref.alloc() : memref<1280xf32>
    %ws_bn_1280_var_s189 = memref.alloc() : memref<1280xf32>
    %s572 = memref.alloc() : memref<627200xf32>
    %s575 = memref.alloc() : memref<12800xf32>
    func.call @conv_im2col(%s314, %ws_conv_col_3386880_s0, %c3386880) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<1505280xf32>, memref<3386880xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_3386880_s0, %s0, %ws_conv_part_4014080_s0, %c125440, %c32, %c27) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<3386880xf32>, memref<864xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_4014080_s0, %s315, %c4014080) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @tensor_op(%s160, %s163, %s166, %s169, %s172, %s175, %s178, %s181, %s184, %s187, %s190, %s193, %s196, %s199, %s202, %s205, %s208, %s211, %s214, %s217, %s220, %s223, %s226, %s229, %s232, %s235, %s238, %s241, %s244, %s247, %s250, %s253, %s256, %s259, %s262, %s265, %s268, %s271, %s274, %s277, %s280, %s283, %s286, %s289, %s292, %s295, %s298, %s301, %s304, %s307, %s310, %s313, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s315, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s315, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s318, %s319, %ws_bn_32_var_s2, %s158, %s159, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s315, %s318, %s319, %s1, %s2, %s317, %c4014080) {kcert.stage = "s3_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_folds(%s317, %s3, %s320, %c320) {kcert.stage = "s5_archived_conv_folds"} : (memref<4014080xf32>, memref<288xf32>, memref<4014080xf32>, index) -> ()
    func.call @bn_partials_shifted(%s320, %ws_bn_16384_a_s6, %ws_bn_16384_b_s6, %c32) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s320, %ws_bn_16384_a_s6, %ws_bn_16384_b_s6, %s323, %s324, %ws_bn_32_var_s6, %s161, %s162, %c32) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s320, %s323, %s324, %s4, %s5, %s322, %c4014080) {kcert.stage = "s7_archived_bn_apply"} : (memref<4014080xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_weight_replicate(%s6, %ws_conv_wrep_5120_s9, %c5120) {kcert.stage = "s9_archived_conv_grouped_gemm_0"} : (memref<512xf32>, memref<5120xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_5120_s9, %s322, %s325, %c160, %c12544, %c32) {kcert.stage = "s9_archived_conv_grouped_gemm_1"} : (memref<5120xf32>, memref<4014080xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s325, %ws_bn_8192_a_s10, %ws_bn_8192_b_s10, %c16) {kcert.stage = "s10_archived_bn_stats_0"} : (memref<2007040xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s325, %ws_bn_8192_a_s10, %ws_bn_8192_b_s10, %s328, %s329, %ws_bn_16_var_s10, %s164, %s165, %c16) {kcert.stage = "s10_archived_bn_stats_1"} : (memref<2007040xf32>, memref<8192xf32>, memref<8192xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @bn_apply_0(%s325, %s328, %s329, %s7, %s8, %s327, %c2007040) {kcert.stage = "s11_archived_bn_apply"} : (memref<2007040xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d(%s327, %s9, %s330, %c960) {kcert.stage = "s12_archived_conv_tf32"} : (memref<2007040xf32>, memref<1536xf32>, memref<12042240xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s330, %ws_bn_49152_a_s13, %ws_bn_49152_b_s13, %c96) {kcert.stage = "s13_archived_bn_stats_0"} : (memref<12042240xf32>, memref<49152xf32>, memref<49152xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s330, %ws_bn_49152_a_s13, %ws_bn_49152_b_s13, %s333, %s334, %ws_bn_96_var_s13, %c96) {kcert.stage = "s13_archived_bn_stats_1"} : (memref<12042240xf32>, memref<49152xf32>, memref<49152xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_update(%s167, %s168, %s333, %ws_bn_96_var_s13, %c96) {kcert.stage = "s13_archived_bn_stats_2"} : (memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_1(%s330, %s333, %s334, %s10, %s11, %s332, %c12042240) {kcert.stage = "s14_archived_bn_apply"} : (memref<12042240xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<12042240xf32>, index) -> ()
    func.call @conv_folds_0(%s332, %s12, %s335, %c960) {kcert.stage = "s16_archived_conv_folds"} : (memref<12042240xf32>, memref<864xf32>, memref<3010560xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s335, %ws_bn_21504_a_s17, %ws_bn_21504_b_s17, %c96) {kcert.stage = "s17_archived_bn_stats_0"} : (memref<3010560xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s335, %ws_bn_21504_a_s17, %ws_bn_21504_b_s17, %s338, %s339, %ws_bn_96_var_s17, %s170, %s171, %c96) {kcert.stage = "s17_archived_bn_stats_1"} : (memref<3010560xf32>, memref<21504xf32>, memref<21504xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_2(%s335, %s338, %s339, %s13, %s14, %s337, %c3010560) {kcert.stage = "s18_archived_bn_apply"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<3010560xf32>, index) -> ()
    func.call @conv2d_0(%s337, %s15, %s340, %c240) {kcert.stage = "s20_archived_conv_tf32"} : (memref<3010560xf32>, memref<2304xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s340, %ws_bn_5376_a_s21, %ws_bn_5376_b_s21, %c24) {kcert.stage = "s21_archived_bn_stats_0"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s340, %ws_bn_5376_a_s21, %ws_bn_5376_b_s21, %s343, %s344, %ws_bn_24_var_s21, %s173, %s174, %c24) {kcert.stage = "s21_archived_bn_stats_1"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply_3(%s340, %s343, %s344, %s16, %s17, %s342, %c752640) {kcert.stage = "s22_archived_bn_apply"} : (memref<752640xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<752640xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s18, %s342, %s345, %c1440, %c3136, %c24) {kcert.stage = "s23_archived_conv_1x1_tf32"} : (memref<3456xf32>, memref<752640xf32>, memref<4515840xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s345, %ws_bn_32256_a_s24, %ws_bn_32256_b_s24, %c144) {kcert.stage = "s24_archived_bn_stats_0"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s345, %ws_bn_32256_a_s24, %ws_bn_32256_b_s24, %s348, %s349, %ws_bn_144_var_s24, %s176, %s177, %c144) {kcert.stage = "s24_archived_bn_stats_1"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_4(%s345, %s348, %s349, %s19, %s20, %s347, %c4515840) {kcert.stage = "s25_archived_bn_apply"} : (memref<4515840xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<4515840xf32>, index) -> ()
    func.call @conv_folds_1(%s347, %s21, %s350, %c1440) {kcert.stage = "s27_archived_conv_folds"} : (memref<4515840xf32>, memref<1296xf32>, memref<4515840xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s350, %ws_bn_32256_a_s28, %ws_bn_32256_b_s28, %c144) {kcert.stage = "s28_archived_bn_stats_0"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s350, %ws_bn_32256_a_s28, %ws_bn_32256_b_s28, %s353, %s354, %ws_bn_144_var_s28, %s179, %s180, %c144) {kcert.stage = "s28_archived_bn_stats_1"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_4(%s350, %s353, %s354, %s22, %s23, %s352, %c4515840) {kcert.stage = "s29_archived_bn_apply"} : (memref<4515840xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<4515840xf32>, index) -> ()
    func.call @conv2d_1(%s352, %s24, %s355, %c240) {kcert.stage = "s31_archived_conv_tf32"} : (memref<4515840xf32>, memref<3456xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s355, %ws_bn_5376_a_s32, %ws_bn_5376_b_s32, %c24) {kcert.stage = "s32_archived_bn_stats_0"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s355, %ws_bn_5376_a_s32, %ws_bn_5376_b_s32, %s358, %s359, %ws_bn_24_var_s32, %s182, %s183, %c24) {kcert.stage = "s32_archived_bn_stats_1"} : (memref<752640xf32>, memref<5376xf32>, memref<5376xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply_3(%s355, %s358, %s359, %s25, %s26, %s357, %c752640) {kcert.stage = "s33_archived_bn_apply"} : (memref<752640xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<752640xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s27, %s357, %s360, %c1440, %c3136, %c24) {kcert.stage = "s34_archived_conv_1x1_tf32"} : (memref<3456xf32>, memref<752640xf32>, memref<4515840xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s360, %ws_bn_32256_a_s35, %ws_bn_32256_b_s35, %c144) {kcert.stage = "s35_archived_bn_stats_0"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s360, %ws_bn_32256_a_s35, %ws_bn_32256_b_s35, %s363, %s364, %ws_bn_144_var_s35, %s185, %s186, %c144) {kcert.stage = "s35_archived_bn_stats_1"} : (memref<4515840xf32>, memref<32256xf32>, memref<32256xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_4(%s360, %s363, %s364, %s28, %s29, %s362, %c4515840) {kcert.stage = "s36_archived_bn_apply"} : (memref<4515840xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<4515840xf32>, index) -> ()
    func.call @conv_folds_2(%s362, %s30, %s365, %c1440) {kcert.stage = "s38_archived_conv_folds"} : (memref<4515840xf32>, memref<1296xf32>, memref<1128960xf32>, index) -> ()
    func.call @bn_partials_shifted_5(%s365, %ws_bn_23040_a_s39, %ws_bn_23040_b_s39, %c144) {kcert.stage = "s39_archived_bn_stats_0"} : (memref<1128960xf32>, memref<23040xf32>, memref<23040xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s365, %ws_bn_23040_a_s39, %ws_bn_23040_b_s39, %s368, %s369, %ws_bn_144_var_s39, %s188, %s189, %c144) {kcert.stage = "s39_archived_bn_stats_1"} : (memref<1128960xf32>, memref<23040xf32>, memref<23040xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_5(%s365, %s368, %s369, %s31, %s32, %s367, %c1128960) {kcert.stage = "s40_archived_bn_apply"} : (memref<1128960xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv2d_2(%s367, %s33, %s370, %c320) {kcert.stage = "s42_archived_conv_tf32"} : (memref<1128960xf32>, memref<4608xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s370, %ws_bn_5120_a_s43, %ws_bn_5120_b_s43, %c32) {kcert.stage = "s43_archived_bn_stats_0"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s370, %ws_bn_5120_a_s43, %ws_bn_5120_b_s43, %s373, %s374, %ws_bn_32_var_s43, %s191, %s192, %c32) {kcert.stage = "s43_archived_bn_stats_1"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_6(%s370, %s373, %s374, %s34, %s35, %s372, %c250880) {kcert.stage = "s44_archived_bn_apply"} : (memref<250880xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%s36, %s372, %s375, %c1920, %c784, %c32) {kcert.stage = "s45_archived_conv_1x1_tf32"} : (memref<6144xf32>, memref<250880xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s375, %ws_bn_30720_a_s46, %ws_bn_30720_b_s46, %c192) {kcert.stage = "s46_archived_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s375, %ws_bn_30720_a_s46, %ws_bn_30720_b_s46, %s378, %s379, %ws_bn_192_var_s46, %s194, %s195, %c192) {kcert.stage = "s46_archived_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_7(%s375, %s378, %s379, %s37, %s38, %s377, %c1505280) {kcert.stage = "s47_archived_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv_folds_3(%s377, %s39, %s380, %c1920) {kcert.stage = "s49_archived_conv_folds"} : (memref<1505280xf32>, memref<1728xf32>, memref<1505280xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s380, %ws_bn_30720_a_s50, %ws_bn_30720_b_s50, %c192) {kcert.stage = "s50_archived_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s380, %ws_bn_30720_a_s50, %ws_bn_30720_b_s50, %s383, %s384, %ws_bn_192_var_s50, %s197, %s198, %c192) {kcert.stage = "s50_archived_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_7(%s380, %s383, %s384, %s40, %s41, %s382, %c1505280) {kcert.stage = "s51_archived_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d_3(%s382, %s42, %s385, %c320) {kcert.stage = "s53_archived_conv_tf32"} : (memref<1505280xf32>, memref<6144xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s385, %ws_bn_5120_a_s54, %ws_bn_5120_b_s54, %c32) {kcert.stage = "s54_archived_bn_stats_0"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s385, %ws_bn_5120_a_s54, %ws_bn_5120_b_s54, %s388, %s389, %ws_bn_32_var_s54, %s200, %s201, %c32) {kcert.stage = "s54_archived_bn_stats_1"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_6(%s385, %s388, %s389, %s43, %s44, %s387, %c250880) {kcert.stage = "s55_archived_bn_apply"} : (memref<250880xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%s45, %s387, %s390, %c1920, %c784, %c32) {kcert.stage = "s56_archived_conv_1x1_tf32"} : (memref<6144xf32>, memref<250880xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s390, %ws_bn_30720_a_s57, %ws_bn_30720_b_s57, %c192) {kcert.stage = "s57_archived_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s390, %ws_bn_30720_a_s57, %ws_bn_30720_b_s57, %s393, %s394, %ws_bn_192_var_s57, %s203, %s204, %c192) {kcert.stage = "s57_archived_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_7(%s390, %s393, %s394, %s46, %s47, %s392, %c1505280) {kcert.stage = "s58_archived_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv_folds_3(%s392, %s48, %s395, %c1920) {kcert.stage = "s60_archived_conv_folds"} : (memref<1505280xf32>, memref<1728xf32>, memref<1505280xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s395, %ws_bn_30720_a_s61, %ws_bn_30720_b_s61, %c192) {kcert.stage = "s61_archived_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s395, %ws_bn_30720_a_s61, %ws_bn_30720_b_s61, %s398, %s399, %ws_bn_192_var_s61, %s206, %s207, %c192) {kcert.stage = "s61_archived_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_7(%s395, %s398, %s399, %s49, %s50, %s397, %c1505280) {kcert.stage = "s62_archived_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv2d_3(%s397, %s51, %s400, %c320) {kcert.stage = "s64_archived_conv_tf32"} : (memref<1505280xf32>, memref<6144xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_6(%s400, %ws_bn_5120_a_s65, %ws_bn_5120_b_s65, %c32) {kcert.stage = "s65_archived_bn_stats_0"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s400, %ws_bn_5120_a_s65, %ws_bn_5120_b_s65, %s403, %s404, %ws_bn_32_var_s65, %s209, %s210, %c32) {kcert.stage = "s65_archived_bn_stats_1"} : (memref<250880xf32>, memref<5120xf32>, memref<5120xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply_6(%s400, %s403, %s404, %s52, %s53, %s402, %c250880) {kcert.stage = "s66_archived_bn_apply"} : (memref<250880xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<250880xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%s54, %s402, %s405, %c1920, %c784, %c32) {kcert.stage = "s67_archived_conv_1x1_tf32"} : (memref<6144xf32>, memref<250880xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s405, %ws_bn_30720_a_s68, %ws_bn_30720_b_s68, %c192) {kcert.stage = "s68_archived_bn_stats_0"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s405, %ws_bn_30720_a_s68, %ws_bn_30720_b_s68, %s408, %s409, %ws_bn_192_var_s68, %s212, %s213, %c192) {kcert.stage = "s68_archived_bn_stats_1"} : (memref<1505280xf32>, memref<30720xf32>, memref<30720xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_7(%s405, %s408, %s409, %s55, %s56, %s407, %c1505280) {kcert.stage = "s69_archived_bn_apply"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @conv_folds_4(%s407, %s57, %s410, %c1920) {kcert.stage = "s71_archived_conv_folds"} : (memref<1505280xf32>, memref<1728xf32>, memref<376320xf32>, index) -> ()
    func.call @bn_partials_shifted_8(%s410, %ws_bn_10752_a_s72, %ws_bn_10752_b_s72, %c192) {kcert.stage = "s72_archived_bn_stats_0"} : (memref<376320xf32>, memref<10752xf32>, memref<10752xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s410, %ws_bn_10752_a_s72, %ws_bn_10752_b_s72, %s413, %s414, %ws_bn_192_var_s72, %s215, %s216, %c192) {kcert.stage = "s72_archived_bn_stats_1"} : (memref<376320xf32>, memref<10752xf32>, memref<10752xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_8(%s410, %s413, %s414, %s58, %s59, %s412, %c376320) {kcert.stage = "s73_archived_bn_apply"} : (memref<376320xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<376320xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s60, %ws_conv_wrep_122880_s75, %c122880) {kcert.stage = "s75_archived_conv_grouped_gemm_0"} : (memref<12288xf32>, memref<122880xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_122880_s75, %s412, %s415, %c640, %c196, %c192) {kcert.stage = "s75_archived_conv_grouped_gemm_1"} : (memref<122880xf32>, memref<376320xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s415, %ws_bn_3584_a_s76, %ws_bn_3584_b_s76, %c64) {kcert.stage = "s76_archived_bn_stats_0"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s415, %ws_bn_3584_a_s76, %ws_bn_3584_b_s76, %s418, %s419, %ws_bn_64_var_s76, %s218, %s219, %c64) {kcert.stage = "s76_archived_bn_stats_1"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_9(%s415, %s418, %s419, %s61, %s62, %s417, %c125440) {kcert.stage = "s77_archived_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s63, %s417, %s420, %c3840, %c196, %c64) {kcert.stage = "s78_archived_conv_1x1_tf32"} : (memref<24576xf32>, memref<125440xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_10(%s420, %ws_bn_21504_a_s79, %ws_bn_21504_b_s79, %c384) {kcert.stage = "s79_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s420, %ws_bn_21504_a_s79, %ws_bn_21504_b_s79, %s423, %s424, %ws_bn_384_var_s79, %s221, %s222, %c384) {kcert.stage = "s79_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s420, %s423, %s424, %s64, %s65, %s422, %c752640) {kcert.stage = "s80_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_folds_5(%s422, %s66, %s425, %c3840) {kcert.stage = "s82_archived_conv_folds"} : (memref<752640xf32>, memref<3456xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_10(%s425, %ws_bn_21504_a_s83, %ws_bn_21504_b_s83, %c384) {kcert.stage = "s83_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s425, %ws_bn_21504_a_s83, %ws_bn_21504_b_s83, %s428, %s429, %ws_bn_384_var_s83, %s224, %s225, %c384) {kcert.stage = "s83_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s425, %s428, %s429, %s67, %s68, %s427, %c752640) {kcert.stage = "s84_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s69, %ws_conv_wrep_245760_s86, %c245760) {kcert.stage = "s86_archived_conv_grouped_gemm_0"} : (memref<24576xf32>, memref<245760xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_245760_s86, %s427, %s430, %c640, %c196, %c384) {kcert.stage = "s86_archived_conv_grouped_gemm_1"} : (memref<245760xf32>, memref<752640xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s430, %ws_bn_3584_a_s87, %ws_bn_3584_b_s87, %c64) {kcert.stage = "s87_archived_bn_stats_0"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s430, %ws_bn_3584_a_s87, %ws_bn_3584_b_s87, %s433, %s434, %ws_bn_64_var_s87, %s227, %s228, %c64) {kcert.stage = "s87_archived_bn_stats_1"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_9(%s430, %s433, %s434, %s70, %s71, %s432, %c125440) {kcert.stage = "s88_archived_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s72, %s432, %s435, %c3840, %c196, %c64) {kcert.stage = "s89_archived_conv_1x1_tf32"} : (memref<24576xf32>, memref<125440xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_10(%s435, %ws_bn_21504_a_s90, %ws_bn_21504_b_s90, %c384) {kcert.stage = "s90_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s435, %ws_bn_21504_a_s90, %ws_bn_21504_b_s90, %s438, %s439, %ws_bn_384_var_s90, %s230, %s231, %c384) {kcert.stage = "s90_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s435, %s438, %s439, %s73, %s74, %s437, %c752640) {kcert.stage = "s91_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_folds_5(%s437, %s75, %s440, %c3840) {kcert.stage = "s93_archived_conv_folds"} : (memref<752640xf32>, memref<3456xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_10(%s440, %ws_bn_21504_a_s94, %ws_bn_21504_b_s94, %c384) {kcert.stage = "s94_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s440, %ws_bn_21504_a_s94, %ws_bn_21504_b_s94, %s443, %s444, %ws_bn_384_var_s94, %s233, %s234, %c384) {kcert.stage = "s94_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s440, %s443, %s444, %s76, %s77, %s442, %c752640) {kcert.stage = "s95_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s78, %ws_conv_wrep_245760_s97, %c245760) {kcert.stage = "s97_archived_conv_grouped_gemm_0"} : (memref<24576xf32>, memref<245760xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_245760_s97, %s442, %s445, %c640, %c196, %c384) {kcert.stage = "s97_archived_conv_grouped_gemm_1"} : (memref<245760xf32>, memref<752640xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s445, %ws_bn_3584_a_s98, %ws_bn_3584_b_s98, %c64) {kcert.stage = "s98_archived_bn_stats_0"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s445, %ws_bn_3584_a_s98, %ws_bn_3584_b_s98, %s448, %s449, %ws_bn_64_var_s98, %s236, %s237, %c64) {kcert.stage = "s98_archived_bn_stats_1"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_9(%s445, %s448, %s449, %s79, %s80, %s447, %c125440) {kcert.stage = "s99_archived_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s81, %s447, %s450, %c3840, %c196, %c64) {kcert.stage = "s100_archived_conv_1x1_tf32"} : (memref<24576xf32>, memref<125440xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_10(%s450, %ws_bn_21504_a_s101, %ws_bn_21504_b_s101, %c384) {kcert.stage = "s101_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s450, %ws_bn_21504_a_s101, %ws_bn_21504_b_s101, %s453, %s454, %ws_bn_384_var_s101, %s239, %s240, %c384) {kcert.stage = "s101_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s450, %s453, %s454, %s82, %s83, %s452, %c752640) {kcert.stage = "s102_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_folds_5(%s452, %s84, %s455, %c3840) {kcert.stage = "s104_archived_conv_folds"} : (memref<752640xf32>, memref<3456xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_10(%s455, %ws_bn_21504_a_s105, %ws_bn_21504_b_s105, %c384) {kcert.stage = "s105_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s455, %ws_bn_21504_a_s105, %ws_bn_21504_b_s105, %s458, %s459, %ws_bn_384_var_s105, %s242, %s243, %c384) {kcert.stage = "s105_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s455, %s458, %s459, %s85, %s86, %s457, %c752640) {kcert.stage = "s106_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s87, %ws_conv_wrep_245760_s108, %c245760) {kcert.stage = "s108_archived_conv_grouped_gemm_0"} : (memref<24576xf32>, memref<245760xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_245760_s108, %s457, %s460, %c640, %c196, %c384) {kcert.stage = "s108_archived_conv_grouped_gemm_1"} : (memref<245760xf32>, memref<752640xf32>, memref<125440xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s460, %ws_bn_3584_a_s109, %ws_bn_3584_b_s109, %c64) {kcert.stage = "s109_archived_bn_stats_0"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s460, %ws_bn_3584_a_s109, %ws_bn_3584_b_s109, %s463, %s464, %ws_bn_64_var_s109, %s245, %s246, %c64) {kcert.stage = "s109_archived_bn_stats_1"} : (memref<125440xf32>, memref<3584xf32>, memref<3584xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_9(%s460, %s463, %s464, %s88, %s89, %s462, %c125440) {kcert.stage = "s110_archived_bn_apply"} : (memref<125440xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<125440xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s90, %s462, %s465, %c3840, %c196, %c64) {kcert.stage = "s111_archived_conv_1x1_tf32"} : (memref<24576xf32>, memref<125440xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_10(%s465, %ws_bn_21504_a_s112, %ws_bn_21504_b_s112, %c384) {kcert.stage = "s112_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s465, %ws_bn_21504_a_s112, %ws_bn_21504_b_s112, %s468, %s469, %ws_bn_384_var_s112, %s248, %s249, %c384) {kcert.stage = "s112_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s465, %s468, %s469, %s91, %s92, %s467, %c752640) {kcert.stage = "s113_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_folds_5(%s467, %s93, %s470, %c3840) {kcert.stage = "s115_archived_conv_folds"} : (memref<752640xf32>, memref<3456xf32>, memref<752640xf32>, index) -> ()
    func.call @bn_partials_shifted_10(%s470, %ws_bn_21504_a_s116, %ws_bn_21504_b_s116, %c384) {kcert.stage = "s116_archived_bn_stats_0"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s470, %ws_bn_21504_a_s116, %ws_bn_21504_b_s116, %s473, %s474, %ws_bn_384_var_s116, %s251, %s252, %c384) {kcert.stage = "s116_archived_bn_stats_1"} : (memref<752640xf32>, memref<21504xf32>, memref<21504xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_10(%s470, %s473, %s474, %s94, %s95, %s472, %c752640) {kcert.stage = "s117_archived_bn_apply"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @conv2d_4(%s472, %s96, %s475, %c960) {kcert.stage = "s119_archived_conv_direct"} : (memref<752640xf32>, memref<36864xf32>, memref<188160xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s475, %ws_bn_5376_a_s120, %ws_bn_5376_b_s120, %c96) {kcert.stage = "s120_archived_bn_stats_0"} : (memref<188160xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s475, %ws_bn_5376_a_s120, %ws_bn_5376_b_s120, %s478, %s479, %ws_bn_96_var_s120, %s254, %s255, %c96) {kcert.stage = "s120_archived_bn_stats_1"} : (memref<188160xf32>, memref<5376xf32>, memref<5376xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_11(%s475, %s478, %s479, %s97, %s98, %s477, %c188160) {kcert.stage = "s121_archived_bn_apply"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s99, %s477, %s480, %c5760, %c196, %c96) {kcert.stage = "s122_archived_conv_1x1_tf32"} : (memref<55296xf32>, memref<188160xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_12(%s480, %ws_bn_32256_a_s123, %ws_bn_32256_b_s123, %c576) {kcert.stage = "s123_archived_bn_stats_0"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s480, %ws_bn_32256_a_s123, %ws_bn_32256_b_s123, %s483, %s484, %ws_bn_576_var_s123, %s257, %s258, %c576) {kcert.stage = "s123_archived_bn_stats_1"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_12(%s480, %s483, %s484, %s100, %s101, %s482, %c1128960) {kcert.stage = "s124_archived_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_folds_6(%s482, %s102, %s485, %c5760) {kcert.stage = "s126_archived_conv_folds"} : (memref<1128960xf32>, memref<5184xf32>, memref<1128960xf32>, index) -> ()
    func.call @bn_partials_shifted_12(%s485, %ws_bn_32256_a_s127, %ws_bn_32256_b_s127, %c576) {kcert.stage = "s127_archived_bn_stats_0"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s485, %ws_bn_32256_a_s127, %ws_bn_32256_b_s127, %s488, %s489, %ws_bn_576_var_s127, %s260, %s261, %c576) {kcert.stage = "s127_archived_bn_stats_1"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_12(%s485, %s488, %s489, %s103, %s104, %s487, %c1128960) {kcert.stage = "s128_archived_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s105, %ws_conv_wrep_552960_s130, %c552960) {kcert.stage = "s130_archived_conv_grouped_gemm_0"} : (memref<55296xf32>, memref<552960xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_552960_s130, %s487, %s490, %c960, %c196, %c576) {kcert.stage = "s130_archived_conv_grouped_gemm_1"} : (memref<552960xf32>, memref<1128960xf32>, memref<188160xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_11(%s490, %ws_bn_5376_a_s131, %ws_bn_5376_b_s131, %c96) {kcert.stage = "s131_archived_bn_stats_0"} : (memref<188160xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s490, %ws_bn_5376_a_s131, %ws_bn_5376_b_s131, %s493, %s494, %ws_bn_96_var_s131, %s263, %s264, %c96) {kcert.stage = "s131_archived_bn_stats_1"} : (memref<188160xf32>, memref<5376xf32>, memref<5376xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_11(%s490, %s493, %s494, %s106, %s107, %s492, %c188160) {kcert.stage = "s132_archived_bn_apply"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s108, %s492, %s495, %c5760, %c196, %c96) {kcert.stage = "s133_archived_conv_1x1_tf32"} : (memref<55296xf32>, memref<188160xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_12(%s495, %ws_bn_32256_a_s134, %ws_bn_32256_b_s134, %c576) {kcert.stage = "s134_archived_bn_stats_0"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s495, %ws_bn_32256_a_s134, %ws_bn_32256_b_s134, %s498, %s499, %ws_bn_576_var_s134, %s266, %s267, %c576) {kcert.stage = "s134_archived_bn_stats_1"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_12(%s495, %s498, %s499, %s109, %s110, %s497, %c1128960) {kcert.stage = "s135_archived_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_folds_6(%s497, %s111, %s500, %c5760) {kcert.stage = "s137_archived_conv_folds"} : (memref<1128960xf32>, memref<5184xf32>, memref<1128960xf32>, index) -> ()
    func.call @bn_partials_shifted_12(%s500, %ws_bn_32256_a_s138, %ws_bn_32256_b_s138, %c576) {kcert.stage = "s138_archived_bn_stats_0"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s500, %ws_bn_32256_a_s138, %ws_bn_32256_b_s138, %s503, %s504, %ws_bn_576_var_s138, %s269, %s270, %c576) {kcert.stage = "s138_archived_bn_stats_1"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_12(%s500, %s503, %s504, %s112, %s113, %s502, %c1128960) {kcert.stage = "s139_archived_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s114, %ws_conv_wrep_552960_s141, %c552960) {kcert.stage = "s141_archived_conv_grouped_gemm_0"} : (memref<55296xf32>, memref<552960xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_552960_s141, %s502, %s505, %c960, %c196, %c576) {kcert.stage = "s141_archived_conv_grouped_gemm_1"} : (memref<552960xf32>, memref<1128960xf32>, memref<188160xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_11(%s505, %ws_bn_5376_a_s142, %ws_bn_5376_b_s142, %c96) {kcert.stage = "s142_archived_bn_stats_0"} : (memref<188160xf32>, memref<5376xf32>, memref<5376xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s505, %ws_bn_5376_a_s142, %ws_bn_5376_b_s142, %s508, %s509, %ws_bn_96_var_s142, %s272, %s273, %c96) {kcert.stage = "s142_archived_bn_stats_1"} : (memref<188160xf32>, memref<5376xf32>, memref<5376xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_11(%s505, %s508, %s509, %s115, %s116, %s507, %c188160) {kcert.stage = "s143_archived_bn_apply"} : (memref<188160xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<188160xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s117, %s507, %s510, %c5760, %c196, %c96) {kcert.stage = "s144_archived_conv_1x1_tf32"} : (memref<55296xf32>, memref<188160xf32>, memref<1128960xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_12(%s510, %ws_bn_32256_a_s145, %ws_bn_32256_b_s145, %c576) {kcert.stage = "s145_archived_bn_stats_0"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s510, %ws_bn_32256_a_s145, %ws_bn_32256_b_s145, %s513, %s514, %ws_bn_576_var_s145, %s275, %s276, %c576) {kcert.stage = "s145_archived_bn_stats_1"} : (memref<1128960xf32>, memref<32256xf32>, memref<32256xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_12(%s510, %s513, %s514, %s118, %s119, %s512, %c1128960) {kcert.stage = "s146_archived_bn_apply"} : (memref<1128960xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1128960xf32>, index) -> ()
    func.call @conv_folds_7(%s512, %s120, %s515, %c5760) {kcert.stage = "s148_archived_conv_folds"} : (memref<1128960xf32>, memref<5184xf32>, memref<282240xf32>, index) -> ()
    func.call @bn_partials_shifted_13(%s515, %ws_bn_20160_a_s149, %ws_bn_20160_b_s149, %c576) {kcert.stage = "s149_archived_bn_stats_0"} : (memref<282240xf32>, memref<20160xf32>, memref<20160xf32>, index) -> ()
    func.call @bn_reduce_shifted_13(%s515, %ws_bn_20160_a_s149, %ws_bn_20160_b_s149, %s518, %s519, %ws_bn_576_var_s149, %s278, %s279, %c576) {kcert.stage = "s149_archived_bn_stats_1"} : (memref<282240xf32>, memref<20160xf32>, memref<20160xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_13(%s515, %s518, %s519, %s121, %s122, %s517, %c282240) {kcert.stage = "s150_archived_bn_apply"} : (memref<282240xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<282240xf32>, index) -> ()
    func.call @conv_im2col_0(%s517, %ws_conv_col_294912_s152, %c294912) {kcert.stage = "s152_archived_conv_gemm_0"} : (memref<282240xf32>, memref<294912xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_294912_s152, %s123, %ws_conv_part_327680_s152, %c2048, %c160, %c144) {kcert.stage = "s152_archived_conv_gemm_1"} : (memref<294912xf32>, memref<92160xf32>, memref<327680xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_327680_s152, %s520, %c1600) {kcert.stage = "s152_archived_conv_gemm_2"} : (memref<327680xf32>, memref<78400xf32>, index) -> ()
    func.call @bn_partials_shifted_14(%s520, %ws_bn_5600_a_s153, %ws_bn_5600_b_s153, %c160) {kcert.stage = "s153_archived_bn_stats_0"} : (memref<78400xf32>, memref<5600xf32>, memref<5600xf32>, index) -> ()
    func.call @bn_reduce_shifted_14(%s520, %ws_bn_5600_a_s153, %ws_bn_5600_b_s153, %s523, %s524, %ws_bn_160_var_s153, %s281, %s282, %c160) {kcert.stage = "s153_archived_bn_stats_1"} : (memref<78400xf32>, memref<5600xf32>, memref<5600xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_14(%s520, %s523, %s524, %s124, %s125, %s522, %c78400) {kcert.stage = "s154_archived_bn_apply"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @conv2d_5(%s522, %s126, %s525, %c9600) {kcert.stage = "s155_archived_conv_tf32"} : (memref<78400xf32>, memref<153600xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s525, %ws_bn_33600_a_s156, %ws_bn_33600_b_s156, %c960) {kcert.stage = "s156_archived_bn_stats_0"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s525, %ws_bn_33600_a_s156, %ws_bn_33600_b_s156, %s528, %s529, %ws_bn_960_var_s156, %s284, %s285, %c960) {kcert.stage = "s156_archived_bn_stats_1"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_15(%s525, %s528, %s529, %s127, %s128, %s527, %c470400) {kcert.stage = "s157_archived_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @conv_folds_8(%s527, %s129, %s530, %c9600) {kcert.stage = "s159_archived_conv_folds"} : (memref<470400xf32>, memref<8640xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s530, %ws_bn_33600_a_s160, %ws_bn_33600_b_s160, %c960) {kcert.stage = "s160_archived_bn_stats_0"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s530, %ws_bn_33600_a_s160, %ws_bn_33600_b_s160, %s533, %s534, %ws_bn_960_var_s160, %s287, %s288, %c960) {kcert.stage = "s160_archived_bn_stats_1"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_15(%s530, %s533, %s534, %s130, %s131, %s532, %c470400) {kcert.stage = "s161_archived_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @conv_im2col_1(%s532, %ws_conv_col_491520_s163, %c491520) {kcert.stage = "s163_archived_conv_gemm_0"} : (memref<470400xf32>, memref<491520xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_491520_s163, %s132, %ws_conv_part_655360_s163, %c4096, %c160, %c120) {kcert.stage = "s163_archived_conv_gemm_1"} : (memref<491520xf32>, memref<153600xf32>, memref<655360xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_655360_s163, %s535, %c1600) {kcert.stage = "s163_archived_conv_gemm_2"} : (memref<655360xf32>, memref<78400xf32>, index) -> ()
    func.call @bn_partials_shifted_14(%s535, %ws_bn_5600_a_s164, %ws_bn_5600_b_s164, %c160) {kcert.stage = "s164_archived_bn_stats_0"} : (memref<78400xf32>, memref<5600xf32>, memref<5600xf32>, index) -> ()
    func.call @bn_reduce_shifted_14(%s535, %ws_bn_5600_a_s164, %ws_bn_5600_b_s164, %s538, %s539, %ws_bn_160_var_s164, %s290, %s291, %c160) {kcert.stage = "s164_archived_bn_stats_1"} : (memref<78400xf32>, memref<5600xf32>, memref<5600xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_14(%s535, %s538, %s539, %s133, %s134, %s537, %c78400) {kcert.stage = "s165_archived_bn_apply"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @conv2d_5(%s537, %s135, %s540, %c9600) {kcert.stage = "s166_archived_conv_tf32"} : (memref<78400xf32>, memref<153600xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s540, %ws_bn_33600_a_s167, %ws_bn_33600_b_s167, %c960) {kcert.stage = "s167_archived_bn_stats_0"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s540, %ws_bn_33600_a_s167, %ws_bn_33600_b_s167, %s543, %s544, %ws_bn_960_var_s167, %s293, %s294, %c960) {kcert.stage = "s167_archived_bn_stats_1"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_15(%s540, %s543, %s544, %s136, %s137, %s542, %c470400) {kcert.stage = "s168_archived_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @conv_folds_8(%s542, %s138, %s545, %c9600) {kcert.stage = "s170_archived_conv_folds"} : (memref<470400xf32>, memref<8640xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s545, %ws_bn_33600_a_s171, %ws_bn_33600_b_s171, %c960) {kcert.stage = "s171_archived_bn_stats_0"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s545, %ws_bn_33600_a_s171, %ws_bn_33600_b_s171, %s548, %s549, %ws_bn_960_var_s171, %s296, %s297, %c960) {kcert.stage = "s171_archived_bn_stats_1"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_15(%s545, %s548, %s549, %s139, %s140, %s547, %c470400) {kcert.stage = "s172_archived_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @conv_im2col_1(%s547, %ws_conv_col_491520_s174, %c491520) {kcert.stage = "s174_archived_conv_gemm_0"} : (memref<470400xf32>, memref<491520xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_491520_s174, %s141, %ws_conv_part_655360_s174, %c4096, %c160, %c120) {kcert.stage = "s174_archived_conv_gemm_1"} : (memref<491520xf32>, memref<153600xf32>, memref<655360xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_655360_s174, %s550, %c1600) {kcert.stage = "s174_archived_conv_gemm_2"} : (memref<655360xf32>, memref<78400xf32>, index) -> ()
    func.call @bn_partials_shifted_14(%s550, %ws_bn_5600_a_s175, %ws_bn_5600_b_s175, %c160) {kcert.stage = "s175_archived_bn_stats_0"} : (memref<78400xf32>, memref<5600xf32>, memref<5600xf32>, index) -> ()
    func.call @bn_reduce_shifted_14(%s550, %ws_bn_5600_a_s175, %ws_bn_5600_b_s175, %s553, %s554, %ws_bn_160_var_s175, %s299, %s300, %c160) {kcert.stage = "s175_archived_bn_stats_1"} : (memref<78400xf32>, memref<5600xf32>, memref<5600xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_14(%s550, %s553, %s554, %s142, %s143, %s552, %c78400) {kcert.stage = "s176_archived_bn_apply"} : (memref<78400xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<78400xf32>, index) -> ()
    func.call @conv2d_5(%s552, %s144, %s555, %c9600) {kcert.stage = "s177_archived_conv_tf32"} : (memref<78400xf32>, memref<153600xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s555, %ws_bn_33600_a_s178, %ws_bn_33600_b_s178, %c960) {kcert.stage = "s178_archived_bn_stats_0"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s555, %ws_bn_33600_a_s178, %ws_bn_33600_b_s178, %s558, %s559, %ws_bn_960_var_s178, %s302, %s303, %c960) {kcert.stage = "s178_archived_bn_stats_1"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_15(%s555, %s558, %s559, %s145, %s146, %s557, %c470400) {kcert.stage = "s179_archived_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @conv_folds_8(%s557, %s147, %s560, %c9600) {kcert.stage = "s181_archived_conv_folds"} : (memref<470400xf32>, memref<8640xf32>, memref<470400xf32>, index) -> ()
    func.call @bn_partials_shifted_15(%s560, %ws_bn_33600_a_s182, %ws_bn_33600_b_s182, %c960) {kcert.stage = "s182_archived_bn_stats_0"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, index) -> ()
    func.call @bn_reduce_shifted_15(%s560, %ws_bn_33600_a_s182, %ws_bn_33600_b_s182, %s563, %s564, %ws_bn_960_var_s182, %s305, %s306, %c960) {kcert.stage = "s182_archived_bn_stats_1"} : (memref<470400xf32>, memref<33600xf32>, memref<33600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_15(%s560, %s563, %s564, %s148, %s149, %s562, %c470400) {kcert.stage = "s183_archived_bn_apply"} : (memref<470400xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<470400xf32>, index) -> ()
    func.call @conv_im2col_1(%s562, %ws_conv_col_491520_s185, %c491520) {kcert.stage = "s185_archived_conv_gemm_0"} : (memref<470400xf32>, memref<491520xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_col_491520_s185, %s150, %ws_conv_part_655360_s185, %c2048, %c320, %c240) {kcert.stage = "s185_archived_conv_gemm_1"} : (memref<491520xf32>, memref<307200xf32>, memref<655360xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_655360_s185, %s565, %c3200) {kcert.stage = "s185_archived_conv_gemm_2"} : (memref<655360xf32>, memref<156800xf32>, index) -> ()
    func.call @bn_partials_shifted_16(%s565, %ws_bn_11200_a_s186, %ws_bn_11200_b_s186, %c320) {kcert.stage = "s186_archived_bn_stats_0"} : (memref<156800xf32>, memref<11200xf32>, memref<11200xf32>, index) -> ()
    func.call @bn_reduce_shifted_16(%s565, %ws_bn_11200_a_s186, %ws_bn_11200_b_s186, %s568, %s569, %ws_bn_320_var_s186, %s308, %s309, %c320) {kcert.stage = "s186_archived_bn_stats_1"} : (memref<156800xf32>, memref<11200xf32>, memref<11200xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, index) -> ()
    func.call @bn_apply_16(%s565, %s568, %s569, %s151, %s152, %s567, %c156800) {kcert.stage = "s187_archived_bn_apply"} : (memref<156800xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<320xf32>, memref<156800xf32>, index) -> ()
    func.call @conv_im2col_2(%s567, %ws_conv_col_163840_s188, %c163840) {kcert.stage = "s188_archived_conv_gemm_0"} : (memref<156800xf32>, memref<163840xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_col_163840_s188, %s153, %ws_conv_part_655360_s188, %c512, %c1280, %c320) {kcert.stage = "s188_archived_conv_gemm_1"} : (memref<163840xf32>, memref<409600xf32>, memref<655360xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_655360_s188, %s570, %c627200) {kcert.stage = "s188_archived_conv_gemm_2"} : (memref<655360xf32>, memref<627200xf32>, index) -> ()
    func.call @bn_partials_shifted_17(%s570, %ws_bn_44800_a_s189, %ws_bn_44800_b_s189, %c1280) {kcert.stage = "s189_archived_bn_stats_0"} : (memref<627200xf32>, memref<44800xf32>, memref<44800xf32>, index) -> ()
    func.call @bn_reduce_shifted_17(%s570, %ws_bn_44800_a_s189, %ws_bn_44800_b_s189, %s573, %s574, %ws_bn_1280_var_s189, %s311, %s312, %c1280) {kcert.stage = "s189_archived_bn_stats_1"} : (memref<627200xf32>, memref<44800xf32>, memref<44800xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, index) -> ()
    func.call @bn_apply_17(%s570, %s573, %s574, %s154, %s155, %s572, %c627200) {kcert.stage = "s190_archived_bn_apply"} : (memref<627200xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<1280xf32>, memref<627200xf32>, index) -> ()
    func.call @pool(%s572, %s575, %c10) {kcert.stage = "s192_archived_pool"} : (memref<627200xf32>, memref<12800xf32>, index) -> ()
    func.call @l3_addmm(%s575, %s156, %s576, %s157, %c10, %c1000, %c1280) {kcert.stage = "s193_archived_gemm_tiles"} : (memref<12800xf32>, memref<1280000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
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

  func.func @conv_grouped_gemm(%a: memref<5120xf32>, %b: memref<4014080xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 12544 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 401408 : index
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
          %bv = memref.load %b[%b_index] : memref<4014080xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<2007040xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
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

  func.func @bn_reduce_shifted_0(%x: memref<2007040xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %variance: memref<16xf32>, %running_mean: memref<16xf32>, %running_var: memref<16xf32>, %count: index) {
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

  func.func @bn_apply_0(%x: memref<2007040xf32>, %save_mean: memref<16xf32>, %save_invstd: memref<16xf32>, %weight: memref<16xf32>, %bias: memref<16xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv2d(%input: memref<2007040xf32>, %weight: memref<1536xf32>, %output: memref<12042240xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 12544 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 16 : index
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
          %x = memref.load %input[%address] : memref<2007040xf32>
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
        memref.store %sum, %output[%out_index] : memref<12042240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<12042240xf32>, %partial: memref<49152xf32>, %partial2: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 1204224 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<12042240xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<12042240xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<49152xf32>
        memref.store %t2, %partial2[%out_index] : memref<49152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<12042240xf32>, %partial: memref<49152xf32>, %partial2: memref<49152xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<12042240xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<49152xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<49152xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<96xf32>, %running_var: memref<96xf32>, %save_mean: memref<96xf32>, %variance: memref<96xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<96xf32>
      %mean = memref.load %save_mean[%i] : memref<96xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<96xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<96xf32>
      %old_var = memref.load %running_var[%i] : memref<96xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<96xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_1(%x: memref<12042240xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<12042240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_folds_0(%input: memref<12042240xf32>, %weight: memref<864xf32>, %output: memref<3010560xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %c1204224 = arith.constant 1204224 : index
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
      %batch = arith.divui %r, %c96 : index
      %channel = arith.remui %r, %c96 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c1204224 : index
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
          %xl = memref.load %input[%address] : memref<12042240xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<864xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<3010560xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 301056 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<3010560xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<3010560xf32>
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

  func.func @bn_reduce_shifted_2(%x: memref<3010560xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<3010560xf32>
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

  func.func @bn_apply_2(%x: memref<3010560xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 96 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv2d_0(%input: memref<3010560xf32>, %weight: memref<2304xf32>, %output: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 24 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 301056 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 96 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 56 : index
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
          %x = memref.load %input[%address] : memref<3010560xf32>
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
        memref.store %sum, %output[%out_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<752640xf32>, %partial: memref<5376xf32>, %partial2: memref<5376xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 75264 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<752640xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<752640xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<5376xf32>
        memref.store %t2, %partial2[%out_index] : memref<5376xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<752640xf32>, %partial: memref<5376xf32>, %partial2: memref<5376xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %variance: memref<24xf32>, %running_mean: memref<24xf32>, %running_var: memref<24xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<752640xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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

  func.func @bn_apply_3(%x: memref<752640xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %y: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 24 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched(%a: memref<3456xf32>, %b: memref<752640xf32>, %c: memref<4515840xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 24 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 144 : index
    %sb = arith.constant 75264 : index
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
          %bv = memref.load %b[%b_index] : memref<752640xf32>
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
        memref.store %dot, %c[%c_index] : memref<4515840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<4515840xf32>, %partial: memref<32256xf32>, %partial2: memref<32256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 451584 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<4515840xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<4515840xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<32256xf32>
        memref.store %t2, %partial2[%out_index] : memref<32256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<4515840xf32>, %partial: memref<32256xf32>, %partial2: memref<32256xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %running_mean: memref<144xf32>, %running_var: memref<144xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<4515840xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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

  func.func @bn_apply_4(%x: memref<4515840xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<4515840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_folds_1(%input: memref<4515840xf32>, %weight: memref<1296xf32>, %output: memref<4515840xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %c1 = arith.constant 1 : index
    %c451584 = arith.constant 451584 : index
    %c3136 = arith.constant 3136 : index
    %c9 = arith.constant 9 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c144 : index
      %channel = arith.remui %r, %c144 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c451584 : index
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
          %xl = memref.load %input[%address] : memref<4515840xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1296xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<4515840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_1(%input: memref<4515840xf32>, %weight: memref<3456xf32>, %output: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 24 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 451584 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 144 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 56 : index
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
          %x = memref.load %input[%address] : memref<4515840xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<3456xf32>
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
        memref.store %sum, %output[%out_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_2(%input: memref<4515840xf32>, %weight: memref<1296xf32>, %output: memref<1128960xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %c1 = arith.constant 1 : index
    %c451584 = arith.constant 451584 : index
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
      %batch = arith.divui %r, %c144 : index
      %channel = arith.remui %r, %c144 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c451584 : index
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
          %xl = memref.load %input[%address] : memref<4515840xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1296xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1128960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_5(%x: memref<1128960xf32>, %partial: memref<23040xf32>, %partial2: memref<23040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 112896 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1128960xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1128960xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<23040xf32>
        memref.store %t2, %partial2[%out_index] : memref<23040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_5(%x: memref<1128960xf32>, %partial: memref<23040xf32>, %partial2: memref<23040xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %running_mean: memref<144xf32>, %running_var: memref<144xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<1128960xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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

  func.func @bn_apply_5(%x: memref<1128960xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<1128960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 144 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv2d_2(%input: memref<1128960xf32>, %weight: memref<4608xf32>, %output: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 112896 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 144 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 28 : index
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
          %x = memref.load %input[%address] : memref<1128960xf32>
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
          %next = math.fma %wr, %xr, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_6(%x: memref<250880xf32>, %partial: memref<5120xf32>, %partial2: memref<5120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 25088 : index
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
        %center = memref.load %x[%plane] : memref<250880xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<250880xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<5120xf32>
        memref.store %t2, %partial2[%out_index] : memref<5120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_6(%x: memref<250880xf32>, %partial: memref<5120xf32>, %partial2: memref<5120xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %running_mean: memref<32xf32>, %running_var: memref<32xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<250880xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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

  func.func @bn_apply_6(%x: memref<250880xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_0(%a: memref<6144xf32>, %b: memref<250880xf32>, %c: memref<1505280xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 784 : index
    %rb = arith.constant 192 : index
    %sb = arith.constant 25088 : index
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
          %av = memref.load %a[%a_index] : memref<6144xf32>
          %bv = memref.load %b[%b_index] : memref<250880xf32>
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
        memref.store %dot, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_7(%x: memref<1505280xf32>, %partial: memref<30720xf32>, %partial2: memref<30720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 150528 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1505280xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1505280xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<30720xf32>
        memref.store %t2, %partial2[%out_index] : memref<30720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_7(%x: memref<1505280xf32>, %partial: memref<30720xf32>, %partial2: memref<30720xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %running_mean: memref<192xf32>, %running_var: memref<192xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<1505280xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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

  func.func @bn_apply_7(%x: memref<1505280xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 192 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_folds_3(%input: memref<1505280xf32>, %weight: memref<1728xf32>, %output: memref<1505280xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c1 = arith.constant 1 : index
    %c150528 = arith.constant 150528 : index
    %c784 = arith.constant 784 : index
    %c9 = arith.constant 9 : index
    %c28 = arith.constant 28 : index
    %c3 = arith.constant 3 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c192 : index
      %channel = arith.remui %r, %c192 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c150528 : index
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
          %xl = memref.load %input[%address] : memref<1505280xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1728xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_3(%input: memref<1505280xf32>, %weight: memref<6144xf32>, %output: memref<250880xf32>, %rows: index) {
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_4(%input: memref<1505280xf32>, %weight: memref<1728xf32>, %output: memref<376320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c1 = arith.constant 1 : index
    %c150528 = arith.constant 150528 : index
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
      %batch = arith.divui %r, %c192 : index
      %channel = arith.remui %r, %c192 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c150528 : index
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
          %xl = memref.load %input[%address] : memref<1505280xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1728xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_8(%x: memref<376320xf32>, %partial: memref<10752xf32>, %partial2: memref<10752xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 37632 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<376320xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<376320xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<10752xf32>
        memref.store %t2, %partial2[%out_index] : memref<10752xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_8(%x: memref<376320xf32>, %partial: memref<10752xf32>, %partial2: memref<10752xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %running_mean: memref<192xf32>, %running_var: memref<192xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<376320xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<10752xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<10752xf32>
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

  func.func @bn_apply_8(%x: memref<376320xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 192 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_weight_replicate_0(%input: memref<12288xf32>, %output: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12288 = arith.constant 12288 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c12288 : index
      %v = memref.load %input[%src] : memref<12288xf32>
      memref.store %v, %output[%i] : memref<122880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<122880xf32>, %b: memref<376320xf32>, %c: memref<125440xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 37632 : index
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
          %av = memref.load %a[%a_index] : memref<122880xf32>
          %bv = memref.load %b[%b_index] : memref<376320xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_9(%x: memref<125440xf32>, %partial: memref<3584xf32>, %partial2: memref<3584xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 12544 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<125440xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<125440xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<3584xf32>
        memref.store %t2, %partial2[%out_index] : memref<3584xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_9(%x: memref<125440xf32>, %partial: memref<3584xf32>, %partial2: memref<3584xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<125440xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<3584xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<3584xf32>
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

  func.func @bn_apply_9(%x: memref<125440xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<125440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_1(%a: memref<24576xf32>, %b: memref<125440xf32>, %c: memref<752640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 384 : index
    %sb = arith.constant 12544 : index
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
          %av = memref.load %a[%a_index] : memref<24576xf32>
          %bv = memref.load %b[%b_index] : memref<125440xf32>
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

  func.func @bn_partials_shifted_10(%x: memref<752640xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 75264 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<752640xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<752640xf32>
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

  func.func @bn_reduce_shifted_10(%x: memref<752640xf32>, %partial: memref<21504xf32>, %partial2: memref<21504xf32>, %save_mean: memref<384xf32>, %save_invstd: memref<384xf32>, %variance: memref<384xf32>, %running_mean: memref<384xf32>, %running_var: memref<384xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<752640xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_10(%x: memref<752640xf32>, %save_mean: memref<384xf32>, %save_invstd: memref<384xf32>, %weight: memref<384xf32>, %bias: memref<384xf32>, %y: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 384 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_folds_5(%input: memref<752640xf32>, %weight: memref<3456xf32>, %output: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c1 = arith.constant 1 : index
    %c75264 = arith.constant 75264 : index
    %c196 = arith.constant 196 : index
    %c9 = arith.constant 9 : index
    %c14 = arith.constant 14 : index
    %c3 = arith.constant 3 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c384 : index
      %channel = arith.remui %r, %c384 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c75264 : index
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
          %xl = memref.load %input[%address] : memref<752640xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<3456xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_1(%input: memref<24576xf32>, %output: memref<245760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c24576 = arith.constant 24576 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c24576 : index
      %v = memref.load %input[%src] : memref<24576xf32>
      memref.store %v, %output[%i] : memref<245760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_1(%a: memref<245760xf32>, %b: memref<752640xf32>, %c: memref<125440xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 75264 : index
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
          %av = memref.load %a[%a_index] : memref<245760xf32>
          %bv = memref.load %b[%b_index] : memref<752640xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<125440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_4(%input: memref<752640xf32>, %weight: memref<36864xf32>, %output: memref<188160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 75264 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 384 : index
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
          %x = memref.load %input[%address] : memref<752640xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<36864xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<188160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_11(%x: memref<188160xf32>, %partial: memref<5376xf32>, %partial2: memref<5376xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 18816 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<188160xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<188160xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<5376xf32>
        memref.store %t2, %partial2[%out_index] : memref<5376xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_11(%x: memref<188160xf32>, %partial: memref<5376xf32>, %partial2: memref<5376xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<188160xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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

  func.func @bn_apply_11(%x: memref<188160xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<188160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_2(%a: memref<55296xf32>, %b: memref<188160xf32>, %c: memref<1128960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 576 : index
    %sb = arith.constant 18816 : index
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
          %av = memref.load %a[%a_index] : memref<55296xf32>
          %bv = memref.load %b[%b_index] : memref<188160xf32>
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

  func.func @bn_partials_shifted_12(%x: memref<1128960xf32>, %partial: memref<32256xf32>, %partial2: memref<32256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 112896 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1128960xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1128960xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<32256xf32>
        memref.store %t2, %partial2[%out_index] : memref<32256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_12(%x: memref<1128960xf32>, %partial: memref<32256xf32>, %partial2: memref<32256xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %variance: memref<576xf32>, %running_mean: memref<576xf32>, %running_var: memref<576xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<1128960xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_12(%x: memref<1128960xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %weight: memref<576xf32>, %bias: memref<576xf32>, %y: memref<1128960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 576 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_folds_6(%input: memref<1128960xf32>, %weight: memref<5184xf32>, %output: memref<1128960xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c576 = arith.constant 576 : index
    %c1 = arith.constant 1 : index
    %c112896 = arith.constant 112896 : index
    %c196 = arith.constant 196 : index
    %c9 = arith.constant 9 : index
    %c14 = arith.constant 14 : index
    %c3 = arith.constant 3 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c576 : index
      %channel = arith.remui %r, %c576 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c112896 : index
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
          %xl = memref.load %input[%address] : memref<1128960xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<5184xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1128960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_2(%input: memref<55296xf32>, %output: memref<552960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c55296 = arith.constant 55296 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c55296 : index
      %v = memref.load %input[%src] : memref<55296xf32>
      memref.store %v, %output[%i] : memref<552960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_2(%a: memref<552960xf32>, %b: memref<1128960xf32>, %c: memref<188160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 96 : index
    %sb = arith.constant 112896 : index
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
          %av = memref.load %a[%a_index] : memref<552960xf32>
          %bv = memref.load %b[%b_index] : memref<1128960xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<188160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_7(%input: memref<1128960xf32>, %weight: memref<5184xf32>, %output: memref<282240xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c576 = arith.constant 576 : index
    %c1 = arith.constant 1 : index
    %c112896 = arith.constant 112896 : index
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
      %batch = arith.divui %r, %c576 : index
      %channel = arith.remui %r, %c576 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c112896 : index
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
          %xl = memref.load %input[%address] : memref<1128960xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<5184xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<282240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_13(%x: memref<282240xf32>, %partial: memref<20160xf32>, %partial2: memref<20160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 28224 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<282240xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<282240xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<20160xf32>
        memref.store %t2, %partial2[%out_index] : memref<20160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_13(%x: memref<282240xf32>, %partial: memref<20160xf32>, %partial2: memref<20160xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %variance: memref<576xf32>, %running_mean: memref<576xf32>, %running_var: memref<576xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<282240xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<20160xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<20160xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_13(%x: memref<282240xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %weight: memref<576xf32>, %bias: memref<576xf32>, %y: memref<282240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 576 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_0(%input: memref<282240xf32>, %output: memref<294912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c576 = arith.constant 576 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c28224 = arith.constant 28224 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c576 : index
      %bp = arith.divui %i, %c576 : index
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
      %bb = arith.muli %b, %c28224 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<282240xf32>
      memref.store %xl, %output[%i] : memref<294912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<294912xf32>, %b: memref<92160xf32>, %c: memref<327680xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 160 : index
    %pb = arith.constant 576 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 144 : index
    %sa = arith.constant 144 : index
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
          %bv = memref.load %b[%b_index] : memref<92160xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<327680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<327680xf32>, %out: memref<78400xf32>, %rows: index) {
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
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<78400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_14(%x: memref<78400xf32>, %partial: memref<5600xf32>, %partial2: memref<5600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 7840 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<78400xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<78400xf32>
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

  func.func @bn_reduce_shifted_14(%x: memref<78400xf32>, %partial: memref<5600xf32>, %partial2: memref<5600xf32>, %save_mean: memref<160xf32>, %save_invstd: memref<160xf32>, %variance: memref<160xf32>, %running_mean: memref<160xf32>, %running_var: memref<160xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<78400xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_14(%x: memref<78400xf32>, %save_mean: memref<160xf32>, %save_invstd: memref<160xf32>, %weight: memref<160xf32>, %bias: memref<160xf32>, %y: memref<78400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 160 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv2d_5(%input: memref<78400xf32>, %weight: memref<153600xf32>, %output: memref<470400xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 960 : index
    %plane = arith.constant 49 : index
    %batch_stride = arith.constant 7840 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 160 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 7 : index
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
          %x = memref.load %input[%address] : memref<78400xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<153600xf32>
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
        memref.store %sum, %output[%out_index] : memref<470400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_15(%x: memref<470400xf32>, %partial: memref<33600xf32>, %partial2: memref<33600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 47040 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<470400xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<470400xf32>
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

  func.func @bn_reduce_shifted_15(%x: memref<470400xf32>, %partial: memref<33600xf32>, %partial2: memref<33600xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %variance: memref<960xf32>, %running_mean: memref<960xf32>, %running_var: memref<960xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<470400xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_15(%x: memref<470400xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %weight: memref<960xf32>, %bias: memref<960xf32>, %y: memref<470400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 960 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_folds_8(%input: memref<470400xf32>, %weight: memref<8640xf32>, %output: memref<470400xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c960 = arith.constant 960 : index
    %c1 = arith.constant 1 : index
    %c47040 = arith.constant 47040 : index
    %c49 = arith.constant 49 : index
    %c9 = arith.constant 9 : index
    %c7 = arith.constant 7 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c960 : index
      %channel = arith.remui %r, %c960 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c47040 : index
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
          %xl = memref.load %input[%address] : memref<470400xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<8640xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<470400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_1(%input: memref<470400xf32>, %output: memref<491520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c960 = arith.constant 960 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c47040 = arith.constant 47040 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c960 : index
      %bp = arith.divui %i, %c960 : index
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
      %bb = arith.muli %b, %c47040 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<470400xf32>
      memref.store %xl, %output[%i] : memref<491520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<491520xf32>, %b: memref<153600xf32>, %c: memref<655360xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 960 : index
    %n = arith.constant 160 : index
    %pb = arith.constant 960 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 120 : index
    %sa = arith.constant 120 : index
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
          %av = memref.load %a[%a_index] : memref<491520xf32>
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
        memref.store %dot, %c[%c_index] : memref<655360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_1(%w: memref<655360xf32>, %out: memref<78400xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c160 = arith.constant 160 : index
    %c49 = arith.constant 49 : index
    %c81920 = arith.constant 81920 : index
    %c8 = arith.constant 8 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c160 : index
      %b = arith.divui %r, %c160 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c160 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c81920 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<655360xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<78400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_2(%a: memref<491520xf32>, %b: memref<307200xf32>, %c: memref<655360xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 960 : index
    %n = arith.constant 320 : index
    %pb = arith.constant 960 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 240 : index
    %sa = arith.constant 240 : index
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
          %av = memref.load %a[%a_index] : memref<491520xf32>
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
        memref.store %dot, %c[%c_index] : memref<655360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_2(%w: memref<655360xf32>, %out: memref<156800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c320 = arith.constant 320 : index
    %c49 = arith.constant 49 : index
    %c163840 = arith.constant 163840 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c320 : index
      %b = arith.divui %r, %c320 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c320 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c163840 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<655360xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<156800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_16(%x: memref<156800xf32>, %partial: memref<11200xf32>, %partial2: memref<11200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 15680 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<156800xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<156800xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<11200xf32>
        memref.store %t2, %partial2[%out_index] : memref<11200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_16(%x: memref<156800xf32>, %partial: memref<11200xf32>, %partial2: memref<11200xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %variance: memref<320xf32>, %running_mean: memref<320xf32>, %running_var: memref<320xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<156800xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<11200xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<11200xf32>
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

  func.func @bn_apply_16(%x: memref<156800xf32>, %save_mean: memref<320xf32>, %save_invstd: memref<320xf32>, %weight: memref<320xf32>, %bias: memref<320xf32>, %y: memref<156800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 320 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_2(%input: memref<156800xf32>, %output: memref<163840xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c320 = arith.constant 320 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c15680 = arith.constant 15680 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c320 : index
      %bp = arith.divui %i, %c320 : index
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
      %bb = arith.muli %b, %c15680 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<156800xf32>
      memref.store %xl, %output[%i] : memref<163840xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<163840xf32>, %b: memref<409600xf32>, %c: memref<655360xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<163840xf32>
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
        memref.store %dot, %c[%c_index] : memref<655360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_3(%w: memref<655360xf32>, %out: memref<627200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c49 : index
      %r = arith.divui %i, %c49 : index
      %channel = arith.remui %r, %c1280 : index
      %b = arith.divui %r, %c1280 : index
      %bp0 = arith.muli %b, %c49 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c1280 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<655360xf32>
      memref.store %v, %out[%i] : memref<627200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_17(%x: memref<627200xf32>, %partial: memref<44800xf32>, %partial2: memref<44800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 62720 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<627200xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<627200xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<44800xf32>
        memref.store %t2, %partial2[%out_index] : memref<44800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_17(%x: memref<627200xf32>, %partial: memref<44800xf32>, %partial2: memref<44800xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %variance: memref<1280xf32>, %running_mean: memref<1280xf32>, %running_var: memref<1280xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<627200xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<44800xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<44800xf32>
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

  func.func @bn_apply_17(%x: memref<627200xf32>, %save_mean: memref<1280xf32>, %save_invstd: memref<1280xf32>, %weight: memref<1280xf32>, %bias: memref<1280xf32>, %y: memref<627200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 1280 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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
