module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s266: memref<1505280xf32>, %s0: memref<648xf32>, %s136: memref<1xi64>, %s139: memref<1xi64>, %s142: memref<1xi64>, %s145: memref<1xi64>, %s148: memref<1xi64>, %s151: memref<1xi64>, %s154: memref<1xi64>, %s157: memref<1xi64>, %s160: memref<1xi64>, %s163: memref<1xi64>, %s166: memref<1xi64>, %s169: memref<1xi64>, %s172: memref<1xi64>, %s175: memref<1xi64>, %s178: memref<1xi64>, %s181: memref<1xi64>, %s184: memref<1xi64>, %s187: memref<1xi64>, %s190: memref<1xi64>, %s193: memref<1xi64>, %s196: memref<1xi64>, %s199: memref<1xi64>, %s202: memref<1xi64>, %s205: memref<1xi64>, %s208: memref<1xi64>, %s211: memref<1xi64>, %s214: memref<1xi64>, %s217: memref<1xi64>, %s220: memref<1xi64>, %s223: memref<1xi64>, %s226: memref<1xi64>, %s229: memref<1xi64>, %s232: memref<1xi64>, %s235: memref<1xi64>, %s238: memref<1xi64>, %s241: memref<1xi64>, %s244: memref<1xi64>, %s247: memref<1xi64>, %s250: memref<1xi64>, %s253: memref<1xi64>, %s256: memref<1xi64>, %s259: memref<1xi64>, %s262: memref<1xi64>, %s265: memref<1xi64>, %s134: memref<24xf32>, %s135: memref<24xf32>, %s1: memref<24xf32>, %s2: memref<24xf32>, %s3: memref<480xf32>, %s137: memref<60xf32>, %s138: memref<60xf32>, %s4: memref<60xf32>, %s5: memref<60xf32>, %s6: memref<540xf32>, %s140: memref<60xf32>, %s141: memref<60xf32>, %s7: memref<60xf32>, %s8: memref<60xf32>, %s9: memref<4800xf32>, %s143: memref<240xf32>, %s144: memref<240xf32>, %s10: memref<240xf32>, %s11: memref<240xf32>, %s12: memref<5760xf32>, %s146: memref<240xf32>, %s147: memref<240xf32>, %s13: memref<240xf32>, %s14: memref<240xf32>, %s15: memref<4800xf32>, %s149: memref<60xf32>, %s150: memref<60xf32>, %s16: memref<60xf32>, %s17: memref<60xf32>, %s18: memref<540xf32>, %s152: memref<60xf32>, %s153: memref<60xf32>, %s19: memref<60xf32>, %s20: memref<60xf32>, %s21: memref<4800xf32>, %s155: memref<240xf32>, %s156: memref<240xf32>, %s22: memref<240xf32>, %s23: memref<240xf32>, %s24: memref<4800xf32>, %s158: memref<60xf32>, %s159: memref<60xf32>, %s25: memref<60xf32>, %s26: memref<60xf32>, %s27: memref<540xf32>, %s161: memref<60xf32>, %s162: memref<60xf32>, %s28: memref<60xf32>, %s29: memref<60xf32>, %s30: memref<4800xf32>, %s164: memref<240xf32>, %s165: memref<240xf32>, %s31: memref<240xf32>, %s32: memref<240xf32>, %s33: memref<9600xf32>, %s167: memref<120xf32>, %s168: memref<120xf32>, %s34: memref<120xf32>, %s35: memref<120xf32>, %s36: memref<1080xf32>, %s170: memref<120xf32>, %s171: memref<120xf32>, %s37: memref<120xf32>, %s38: memref<120xf32>, %s39: memref<19200xf32>, %s173: memref<480xf32>, %s174: memref<480xf32>, %s40: memref<480xf32>, %s41: memref<480xf32>, %s42: memref<115200xf32>, %s176: memref<480xf32>, %s177: memref<480xf32>, %s43: memref<480xf32>, %s44: memref<480xf32>, %s45: memref<19200xf32>, %s179: memref<120xf32>, %s180: memref<120xf32>, %s46: memref<120xf32>, %s47: memref<120xf32>, %s48: memref<1080xf32>, %s182: memref<120xf32>, %s183: memref<120xf32>, %s49: memref<120xf32>, %s50: memref<120xf32>, %s51: memref<19200xf32>, %s185: memref<480xf32>, %s186: memref<480xf32>, %s52: memref<480xf32>, %s53: memref<480xf32>, %s54: memref<19200xf32>, %s188: memref<120xf32>, %s189: memref<120xf32>, %s55: memref<120xf32>, %s56: memref<120xf32>, %s57: memref<1080xf32>, %s191: memref<120xf32>, %s192: memref<120xf32>, %s58: memref<120xf32>, %s59: memref<120xf32>, %s60: memref<19200xf32>, %s194: memref<480xf32>, %s195: memref<480xf32>, %s61: memref<480xf32>, %s62: memref<480xf32>, %s63: memref<19200xf32>, %s197: memref<120xf32>, %s198: memref<120xf32>, %s64: memref<120xf32>, %s65: memref<120xf32>, %s66: memref<1080xf32>, %s200: memref<120xf32>, %s201: memref<120xf32>, %s67: memref<120xf32>, %s68: memref<120xf32>, %s69: memref<19200xf32>, %s203: memref<480xf32>, %s204: memref<480xf32>, %s70: memref<480xf32>, %s71: memref<480xf32>, %s72: memref<19200xf32>, %s206: memref<120xf32>, %s207: memref<120xf32>, %s73: memref<120xf32>, %s74: memref<120xf32>, %s75: memref<1080xf32>, %s209: memref<120xf32>, %s210: memref<120xf32>, %s76: memref<120xf32>, %s77: memref<120xf32>, %s78: memref<19200xf32>, %s212: memref<480xf32>, %s213: memref<480xf32>, %s79: memref<480xf32>, %s80: memref<480xf32>, %s81: memref<19200xf32>, %s215: memref<120xf32>, %s216: memref<120xf32>, %s82: memref<120xf32>, %s83: memref<120xf32>, %s84: memref<1080xf32>, %s218: memref<120xf32>, %s219: memref<120xf32>, %s85: memref<120xf32>, %s86: memref<120xf32>, %s87: memref<19200xf32>, %s221: memref<480xf32>, %s222: memref<480xf32>, %s88: memref<480xf32>, %s89: memref<480xf32>, %s90: memref<19200xf32>, %s224: memref<120xf32>, %s225: memref<120xf32>, %s91: memref<120xf32>, %s92: memref<120xf32>, %s93: memref<1080xf32>, %s227: memref<120xf32>, %s228: memref<120xf32>, %s94: memref<120xf32>, %s95: memref<120xf32>, %s96: memref<19200xf32>, %s230: memref<480xf32>, %s231: memref<480xf32>, %s97: memref<480xf32>, %s98: memref<480xf32>, %s99: memref<38400xf32>, %s233: memref<240xf32>, %s234: memref<240xf32>, %s100: memref<240xf32>, %s101: memref<240xf32>, %s102: memref<2160xf32>, %s236: memref<240xf32>, %s237: memref<240xf32>, %s103: memref<240xf32>, %s104: memref<240xf32>, %s105: memref<76800xf32>, %s239: memref<960xf32>, %s240: memref<960xf32>, %s106: memref<960xf32>, %s107: memref<960xf32>, %s108: memref<460800xf32>, %s242: memref<960xf32>, %s243: memref<960xf32>, %s109: memref<960xf32>, %s110: memref<960xf32>, %s111: memref<76800xf32>, %s245: memref<240xf32>, %s246: memref<240xf32>, %s112: memref<240xf32>, %s113: memref<240xf32>, %s114: memref<2160xf32>, %s248: memref<240xf32>, %s249: memref<240xf32>, %s115: memref<240xf32>, %s116: memref<240xf32>, %s117: memref<76800xf32>, %s251: memref<960xf32>, %s252: memref<960xf32>, %s118: memref<960xf32>, %s119: memref<960xf32>, %s120: memref<76800xf32>, %s254: memref<240xf32>, %s255: memref<240xf32>, %s121: memref<240xf32>, %s122: memref<240xf32>, %s123: memref<2160xf32>, %s257: memref<240xf32>, %s258: memref<240xf32>, %s124: memref<240xf32>, %s125: memref<240xf32>, %s126: memref<76800xf32>, %s260: memref<960xf32>, %s261: memref<960xf32>, %s127: memref<960xf32>, %s128: memref<960xf32>, %s129: memref<983040xf32>, %s263: memref<1024xf32>, %s264: memref<1024xf32>, %s130: memref<1024xf32>, %s131: memref<1024xf32>, %s132: memref<1024000xf32>, %s531: memref<10000xf32>, %s133: memref<1000xf32>) {
    %c1532280 = arith.constant 1532280 : index
    %c1152 = arith.constant 1152 : index
    %c240 = arith.constant 240 : index
    %c1 = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %c3010560 = arith.constant 3010560 : index
    %c600 = arith.constant 600 : index
    %c60 = arith.constant 60 : index
    %c1881600 = arith.constant 1881600 : index
    %c48000 = arith.constant 48000 : index
    %c2400 = arith.constant 2400 : index
    %c3136 = arith.constant 3136 : index
    %c20 = arith.constant 20 : index
    %c7526400 = arith.constant 7526400 : index
    %c57600 = arith.constant 57600 : index
    %c96000 = arith.constant 96000 : index
    %c1200 = arith.constant 1200 : index
    %c80 = arith.constant 80 : index
    %c120 = arith.constant 120 : index
    %c3763200 = arith.constant 3763200 : index
    %c192000 = arith.constant 192000 : index
    %c4800 = arith.constant 4800 : index
    %c40 = arith.constant 40 : index
    %c480 = arith.constant 480 : index
    %c15052800 = arith.constant 15052800 : index
    %c0 = arith.constant 0 : index
    %c752640 = arith.constant 752640 : index
    %c1505280 = arith.constant 1505280 : index
    %c2257920 = arith.constant 2257920 : index
    %c4515840 = arith.constant 4515840 : index
    %c6021120 = arith.constant 6021120 : index
    %c9031680 = arith.constant 9031680 : index
    %c5268480 = arith.constant 5268480 : index
    %c10536960 = arith.constant 10536960 : index
    %c12042240 = arith.constant 12042240 : index
    %c6773760 = arith.constant 6773760 : index
    %c13547520 = arith.constant 13547520 : index
    %c160 = arith.constant 160 : index
    %c384000 = arith.constant 384000 : index
    %c768000 = arith.constant 768000 : index
    %c9600 = arith.constant 9600 : index
    %c960 = arith.constant 960 : index
    %c30105600 = arith.constant 30105600 : index
    %c4608000 = arith.constant 4608000 : index
    %c320 = arith.constant 320 : index
    %c9830400 = arith.constant 9830400 : index
    %c10240 = arith.constant 10240 : index
    %c1024 = arith.constant 1024 : index
    %c32112640 = arith.constant 32112640 : index
    %c10 = arith.constant 10 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_s2d_x_1532280_s0 = memref.alloc() : memref<1532280xf32>
    %ws_conv_s2d_w_1152_s0 = memref.alloc() : memref<1152xf32>
    %s267 = memref.alloc() : memref<3010560xf32>
    %ws_bn_12288_a_s2 = memref.alloc() : memref<12288xf32>
    %ws_bn_12288_b_s2 = memref.alloc() : memref<12288xf32>
    %s270 = memref.alloc() : memref<24xf32>
    %s271 = memref.alloc() : memref<24xf32>
    %ws_bn_24_var_s2 = memref.alloc() : memref<24xf32>
    %s272 = memref.alloc() : memref<3010560xf32>
    %s273 = memref.alloc() : memref<752640xf32>
    %s275 = memref.alloc() : memref<1881600xf32>
    %ws_bn_13440_a_s7 = memref.alloc() : memref<13440xf32>
    %ws_bn_13440_b_s7 = memref.alloc() : memref<13440xf32>
    %s278 = memref.alloc() : memref<60xf32>
    %s279 = memref.alloc() : memref<60xf32>
    %ws_bn_60_var_s7 = memref.alloc() : memref<60xf32>
    %s280 = memref.alloc() : memref<1881600xf32>
    %s281 = memref.alloc() : memref<1881600xf32>
    %ws_bn_13440_a_s11 = memref.alloc() : memref<13440xf32>
    %ws_bn_13440_b_s11 = memref.alloc() : memref<13440xf32>
    %s284 = memref.alloc() : memref<60xf32>
    %s285 = memref.alloc() : memref<60xf32>
    %ws_bn_60_var_s11 = memref.alloc() : memref<60xf32>
    %s283 = memref.alloc() : memref<1881600xf32>
    %s286 = memref.alloc() : memref<1881600xf32>
    %ws_conv_wrep_48000_s14 = memref.alloc() : memref<48000xf32>
    %s287 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s15 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s15 = memref.alloc() : memref<53760xf32>
    %s290 = memref.alloc() : memref<240xf32>
    %s291 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s15 = memref.alloc() : memref<240xf32>
    %s292 = memref.alloc() : memref<7526400xf32>
    %ws_conv_wrep_57600_s18 = memref.alloc() : memref<57600xf32>
    %s293 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s19 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s19 = memref.alloc() : memref<53760xf32>
    %s296 = memref.alloc() : memref<240xf32>
    %s297 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s19 = memref.alloc() : memref<240xf32>
    %s298 = memref.alloc() : memref<1881600xf32>
    %ws_bn_13440_a_s23 = memref.alloc() : memref<13440xf32>
    %ws_bn_13440_b_s23 = memref.alloc() : memref<13440xf32>
    %s301 = memref.alloc() : memref<60xf32>
    %s302 = memref.alloc() : memref<60xf32>
    %ws_bn_60_var_s23 = memref.alloc() : memref<60xf32>
    %s303 = memref.alloc() : memref<1881600xf32>
    %s304 = memref.alloc() : memref<1881600xf32>
    %ws_bn_13440_a_s27 = memref.alloc() : memref<13440xf32>
    %ws_bn_13440_b_s27 = memref.alloc() : memref<13440xf32>
    %s307 = memref.alloc() : memref<60xf32>
    %s308 = memref.alloc() : memref<60xf32>
    %ws_bn_60_var_s27 = memref.alloc() : memref<60xf32>
    %s306 = memref.alloc() : memref<1881600xf32>
    %s309 = memref.alloc() : memref<1881600xf32>
    %ws_conv_wrep_48000_s30 = memref.alloc() : memref<48000xf32>
    %s310 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s31 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s31 = memref.alloc() : memref<53760xf32>
    %s313 = memref.alloc() : memref<240xf32>
    %s314 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s31 = memref.alloc() : memref<240xf32>
    %s312 = memref.alloc() : memref<7526400xf32>
    %s315 = memref.alloc() : memref<7526400xf32>
    %s316 = memref.alloc() : memref<1881600xf32>
    %ws_bn_13440_a_s36 = memref.alloc() : memref<13440xf32>
    %ws_bn_13440_b_s36 = memref.alloc() : memref<13440xf32>
    %s319 = memref.alloc() : memref<60xf32>
    %s320 = memref.alloc() : memref<60xf32>
    %ws_bn_60_var_s36 = memref.alloc() : memref<60xf32>
    %s321 = memref.alloc() : memref<1881600xf32>
    %s322 = memref.alloc() : memref<1881600xf32>
    %ws_bn_13440_a_s40 = memref.alloc() : memref<13440xf32>
    %ws_bn_13440_b_s40 = memref.alloc() : memref<13440xf32>
    %s325 = memref.alloc() : memref<60xf32>
    %s326 = memref.alloc() : memref<60xf32>
    %ws_bn_60_var_s40 = memref.alloc() : memref<60xf32>
    %s324 = memref.alloc() : memref<1881600xf32>
    %s327 = memref.alloc() : memref<1881600xf32>
    %ws_conv_wrep_48000_s43 = memref.alloc() : memref<48000xf32>
    %s328 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s44 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s44 = memref.alloc() : memref<53760xf32>
    %s331 = memref.alloc() : memref<240xf32>
    %s332 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s44 = memref.alloc() : memref<240xf32>
    %s330 = memref.alloc() : memref<7526400xf32>
    %s333 = memref.alloc() : memref<7526400xf32>
    %ws_conv_wrep_96000_s48 = memref.alloc() : memref<96000xf32>
    %s334 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s49 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s49 = memref.alloc() : memref<26880xf32>
    %s337 = memref.alloc() : memref<120xf32>
    %s338 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s49 = memref.alloc() : memref<120xf32>
    %s339 = memref.alloc() : memref<3763200xf32>
    %s340 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s53 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s53 = memref.alloc() : memref<26880xf32>
    %s343 = memref.alloc() : memref<120xf32>
    %s344 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s53 = memref.alloc() : memref<120xf32>
    %s342 = memref.alloc() : memref<3763200xf32>
    %s345 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s56 = memref.alloc() : memref<192000xf32>
    %s346 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s57 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s57 = memref.alloc() : memref<107520xf32>
    %s349 = memref.alloc() : memref<480xf32>
    %s350 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s57 = memref.alloc() : memref<480xf32>
    %s351 = memref.alloc() : memref<15052800xf32>
    %s352 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s61 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s61 = memref.alloc() : memref<107520xf32>
    %s355 = memref.alloc() : memref<480xf32>
    %s356 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s61 = memref.alloc() : memref<480xf32>
    %ws_conv_wrep_192000_s64 = memref.alloc() : memref<192000xf32>
    %s357 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s65 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s65 = memref.alloc() : memref<26880xf32>
    %s360 = memref.alloc() : memref<120xf32>
    %s361 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s65 = memref.alloc() : memref<120xf32>
    %s362 = memref.alloc() : memref<3763200xf32>
    %s363 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s69 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s69 = memref.alloc() : memref<26880xf32>
    %s366 = memref.alloc() : memref<120xf32>
    %s367 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s69 = memref.alloc() : memref<120xf32>
    %s365 = memref.alloc() : memref<3763200xf32>
    %s368 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s72 = memref.alloc() : memref<192000xf32>
    %s369 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s73 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s73 = memref.alloc() : memref<107520xf32>
    %s372 = memref.alloc() : memref<480xf32>
    %s373 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s73 = memref.alloc() : memref<480xf32>
    %s371 = memref.alloc() : memref<15052800xf32>
    %s374 = memref.alloc() : memref<15052800xf32>
    %ws_conv_wrep_192000_s77 = memref.alloc() : memref<192000xf32>
    %s375 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s78 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s78 = memref.alloc() : memref<26880xf32>
    %s378 = memref.alloc() : memref<120xf32>
    %s379 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s78 = memref.alloc() : memref<120xf32>
    %s380 = memref.alloc() : memref<3763200xf32>
    %s381 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s82 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s82 = memref.alloc() : memref<26880xf32>
    %s384 = memref.alloc() : memref<120xf32>
    %s385 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s82 = memref.alloc() : memref<120xf32>
    %s383 = memref.alloc() : memref<3763200xf32>
    %s386 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s85 = memref.alloc() : memref<192000xf32>
    %s387 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s86 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s86 = memref.alloc() : memref<107520xf32>
    %s390 = memref.alloc() : memref<480xf32>
    %s391 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s86 = memref.alloc() : memref<480xf32>
    %s389 = memref.alloc() : memref<15052800xf32>
    %s392 = memref.alloc() : memref<15052800xf32>
    %ws_conv_wrep_192000_s90 = memref.alloc() : memref<192000xf32>
    %s393 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s91 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s91 = memref.alloc() : memref<26880xf32>
    %s396 = memref.alloc() : memref<120xf32>
    %s397 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s91 = memref.alloc() : memref<120xf32>
    %s398 = memref.alloc() : memref<3763200xf32>
    %s399 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s95 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s95 = memref.alloc() : memref<26880xf32>
    %s402 = memref.alloc() : memref<120xf32>
    %s403 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s95 = memref.alloc() : memref<120xf32>
    %s401 = memref.alloc() : memref<3763200xf32>
    %s404 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s98 = memref.alloc() : memref<192000xf32>
    %s405 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s99 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s99 = memref.alloc() : memref<107520xf32>
    %s408 = memref.alloc() : memref<480xf32>
    %s409 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s99 = memref.alloc() : memref<480xf32>
    %s407 = memref.alloc() : memref<15052800xf32>
    %s410 = memref.alloc() : memref<15052800xf32>
    %ws_conv_wrep_192000_s103 = memref.alloc() : memref<192000xf32>
    %s411 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s104 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s104 = memref.alloc() : memref<26880xf32>
    %s414 = memref.alloc() : memref<120xf32>
    %s415 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s104 = memref.alloc() : memref<120xf32>
    %s416 = memref.alloc() : memref<3763200xf32>
    %s417 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s108 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s108 = memref.alloc() : memref<26880xf32>
    %s420 = memref.alloc() : memref<120xf32>
    %s421 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s108 = memref.alloc() : memref<120xf32>
    %s419 = memref.alloc() : memref<3763200xf32>
    %s422 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s111 = memref.alloc() : memref<192000xf32>
    %s423 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s112 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s112 = memref.alloc() : memref<107520xf32>
    %s426 = memref.alloc() : memref<480xf32>
    %s427 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s112 = memref.alloc() : memref<480xf32>
    %s425 = memref.alloc() : memref<15052800xf32>
    %s428 = memref.alloc() : memref<15052800xf32>
    %ws_conv_wrep_192000_s116 = memref.alloc() : memref<192000xf32>
    %s429 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s117 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s117 = memref.alloc() : memref<26880xf32>
    %s432 = memref.alloc() : memref<120xf32>
    %s433 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s117 = memref.alloc() : memref<120xf32>
    %s434 = memref.alloc() : memref<3763200xf32>
    %s435 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s121 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s121 = memref.alloc() : memref<26880xf32>
    %s438 = memref.alloc() : memref<120xf32>
    %s439 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s121 = memref.alloc() : memref<120xf32>
    %s437 = memref.alloc() : memref<3763200xf32>
    %s440 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s124 = memref.alloc() : memref<192000xf32>
    %s441 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s125 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s125 = memref.alloc() : memref<107520xf32>
    %s444 = memref.alloc() : memref<480xf32>
    %s445 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s125 = memref.alloc() : memref<480xf32>
    %s443 = memref.alloc() : memref<15052800xf32>
    %s446 = memref.alloc() : memref<15052800xf32>
    %ws_conv_wrep_192000_s129 = memref.alloc() : memref<192000xf32>
    %s447 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s130 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s130 = memref.alloc() : memref<26880xf32>
    %s450 = memref.alloc() : memref<120xf32>
    %s451 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s130 = memref.alloc() : memref<120xf32>
    %s452 = memref.alloc() : memref<3763200xf32>
    %s453 = memref.alloc() : memref<3763200xf32>
    %ws_bn_26880_a_s134 = memref.alloc() : memref<26880xf32>
    %ws_bn_26880_b_s134 = memref.alloc() : memref<26880xf32>
    %s456 = memref.alloc() : memref<120xf32>
    %s457 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s134 = memref.alloc() : memref<120xf32>
    %s455 = memref.alloc() : memref<3763200xf32>
    %s458 = memref.alloc() : memref<3763200xf32>
    %ws_conv_wrep_192000_s137 = memref.alloc() : memref<192000xf32>
    %s459 = memref.alloc() : memref<15052800xf32>
    %ws_bn_107520_a_s138 = memref.alloc() : memref<107520xf32>
    %ws_bn_107520_b_s138 = memref.alloc() : memref<107520xf32>
    %s462 = memref.alloc() : memref<480xf32>
    %s463 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s138 = memref.alloc() : memref<480xf32>
    %s461 = memref.alloc() : memref<15052800xf32>
    %s464 = memref.alloc() : memref<15052800xf32>
    %ws_conv_wrep_384000_s142 = memref.alloc() : memref<384000xf32>
    %s465 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s143 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s143 = memref.alloc() : memref<53760xf32>
    %s468 = memref.alloc() : memref<240xf32>
    %s469 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s143 = memref.alloc() : memref<240xf32>
    %s470 = memref.alloc() : memref<7526400xf32>
    %s471 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s147 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s147 = memref.alloc() : memref<53760xf32>
    %s474 = memref.alloc() : memref<240xf32>
    %s475 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s147 = memref.alloc() : memref<240xf32>
    %s473 = memref.alloc() : memref<7526400xf32>
    %s476 = memref.alloc() : memref<7526400xf32>
    %ws_conv_wrep_768000_s150 = memref.alloc() : memref<768000xf32>
    %s477 = memref.alloc() : memref<30105600xf32>
    %ws_bn_122880_a_s151 = memref.alloc() : memref<122880xf32>
    %ws_bn_122880_b_s151 = memref.alloc() : memref<122880xf32>
    %s480 = memref.alloc() : memref<960xf32>
    %s481 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s151 = memref.alloc() : memref<960xf32>
    %s482 = memref.alloc() : memref<30105600xf32>
    %ws_conv_wrep_4608000_s154 = memref.alloc() : memref<4608000xf32>
    %s483 = memref.alloc() : memref<30105600xf32>
    %ws_bn_122880_a_s155 = memref.alloc() : memref<122880xf32>
    %ws_bn_122880_b_s155 = memref.alloc() : memref<122880xf32>
    %s486 = memref.alloc() : memref<960xf32>
    %s487 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s155 = memref.alloc() : memref<960xf32>
    %ws_conv_wrep_768000_s158 = memref.alloc() : memref<768000xf32>
    %s488 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s159 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s159 = memref.alloc() : memref<53760xf32>
    %s491 = memref.alloc() : memref<240xf32>
    %s492 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s159 = memref.alloc() : memref<240xf32>
    %s493 = memref.alloc() : memref<7526400xf32>
    %s494 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s163 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s163 = memref.alloc() : memref<53760xf32>
    %s497 = memref.alloc() : memref<240xf32>
    %s498 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s163 = memref.alloc() : memref<240xf32>
    %s496 = memref.alloc() : memref<7526400xf32>
    %s499 = memref.alloc() : memref<7526400xf32>
    %ws_conv_wrep_768000_s166 = memref.alloc() : memref<768000xf32>
    %s500 = memref.alloc() : memref<30105600xf32>
    %ws_bn_122880_a_s167 = memref.alloc() : memref<122880xf32>
    %ws_bn_122880_b_s167 = memref.alloc() : memref<122880xf32>
    %s503 = memref.alloc() : memref<960xf32>
    %s504 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s167 = memref.alloc() : memref<960xf32>
    %s502 = memref.alloc() : memref<30105600xf32>
    %s505 = memref.alloc() : memref<30105600xf32>
    %ws_conv_wrep_768000_s171 = memref.alloc() : memref<768000xf32>
    %s506 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s172 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s172 = memref.alloc() : memref<53760xf32>
    %s509 = memref.alloc() : memref<240xf32>
    %s510 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s172 = memref.alloc() : memref<240xf32>
    %s511 = memref.alloc() : memref<7526400xf32>
    %s512 = memref.alloc() : memref<7526400xf32>
    %ws_bn_53760_a_s176 = memref.alloc() : memref<53760xf32>
    %ws_bn_53760_b_s176 = memref.alloc() : memref<53760xf32>
    %s515 = memref.alloc() : memref<240xf32>
    %s516 = memref.alloc() : memref<240xf32>
    %ws_bn_240_var_s176 = memref.alloc() : memref<240xf32>
    %s514 = memref.alloc() : memref<7526400xf32>
    %s517 = memref.alloc() : memref<7526400xf32>
    %ws_conv_wrep_768000_s179 = memref.alloc() : memref<768000xf32>
    %s518 = memref.alloc() : memref<30105600xf32>
    %ws_bn_122880_a_s180 = memref.alloc() : memref<122880xf32>
    %ws_bn_122880_b_s180 = memref.alloc() : memref<122880xf32>
    %s521 = memref.alloc() : memref<960xf32>
    %s522 = memref.alloc() : memref<960xf32>
    %ws_bn_960_var_s180 = memref.alloc() : memref<960xf32>
    %s520 = memref.alloc() : memref<30105600xf32>
    %s523 = memref.alloc() : memref<30105600xf32>
    %ws_conv_wrep_9830400_s184 = memref.alloc() : memref<9830400xf32>
    %s524 = memref.alloc() : memref<32112640xf32>
    %ws_bn_131072_a_s185 = memref.alloc() : memref<131072xf32>
    %ws_bn_131072_b_s185 = memref.alloc() : memref<131072xf32>
    %s527 = memref.alloc() : memref<1024xf32>
    %s528 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s185 = memref.alloc() : memref<1024xf32>
    %s529 = memref.alloc() : memref<32112640xf32>
    %s530 = memref.alloc() : memref<10240xf32>
    %sv_s333_0 = memref.subview %s333[%c0][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_0 = memref.subview %s352[%c0][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_752640 = memref.subview %s333[%c752640][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_1505280 = memref.subview %s352[%c1505280][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_1505280 = memref.subview %s333[%c1505280][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_3010560 = memref.subview %s352[%c3010560][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_2257920 = memref.subview %s333[%c2257920][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_4515840 = memref.subview %s352[%c4515840][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_3010560 = memref.subview %s333[%c3010560][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_6021120 = memref.subview %s352[%c6021120][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_3763200 = memref.subview %s333[%c3763200][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_7526400 = memref.subview %s352[%c7526400][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_4515840 = memref.subview %s333[%c4515840][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_9031680 = memref.subview %s352[%c9031680][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_5268480 = memref.subview %s333[%c5268480][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_10536960 = memref.subview %s352[%c10536960][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_6021120 = memref.subview %s333[%c6021120][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_12042240 = memref.subview %s352[%c12042240][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    %sv_s333_6773760 = memref.subview %s333[%c6773760][752640][1] : memref<7526400xf32> to memref<752640xf32, strided<[1], offset: ?>>
    %sv_s352_13547520 = memref.subview %s352[%c13547520][1505280][1] : memref<15052800xf32> to memref<1505280xf32, strided<[1], offset: ?>>
    func.call @conv_s2d_input(%s266, %ws_conv_s2d_x_1532280_s0, %c1532280) {kcert.stage = "s0_archived_conv_s2d_0"} : (memref<1505280xf32>, memref<1532280xf32>, index) -> ()
    func.call @conv_s2d_weight(%s0, %ws_conv_s2d_w_1152_s0, %c1152) {kcert.stage = "s0_archived_conv_s2d_1"} : (memref<648xf32>, memref<1152xf32>, index) -> ()
    func.call @conv2d(%ws_conv_s2d_x_1532280_s0, %ws_conv_s2d_w_1152_s0, %s267, %c240) {kcert.stage = "s0_archived_conv_s2d_2"} : (memref<1532280xf32>, memref<1152xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op(%s136, %s139, %s142, %s145, %s148, %s151, %s154, %s157, %s160, %s163, %s166, %s169, %s172, %s175, %s178, %s181, %s184, %s187, %s190, %s193, %s196, %s199, %s202, %s205, %s208, %s211, %s214, %s217, %s220, %s223, %s226, %s229, %s232, %s235, %s238, %s241, %s244, %s247, %s250, %s253, %s256, %s259, %s262, %s265, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s267, %ws_bn_12288_a_s2, %ws_bn_12288_b_s2, %c24) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<3010560xf32>, memref<12288xf32>, memref<12288xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s267, %ws_bn_12288_a_s2, %ws_bn_12288_b_s2, %s270, %s271, %ws_bn_24_var_s2, %c24) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<3010560xf32>, memref<12288xf32>, memref<12288xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_update(%s134, %s135, %s270, %ws_bn_24_var_s2, %c24) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @bn_apply(%s267, %s270, %s271, %s1, %s2, %s272, %c3010560) {kcert.stage = "s3_archived_bn_apply"} : (memref<3010560xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<3010560xf32>, index) -> ()
    func.call @pool(%s272, %s273, %c240) {kcert.stage = "s5_archived_pool"} : (memref<3010560xf32>, memref<752640xf32>, index) -> ()
    func.call @conv_folds(%s273, %s3, %s275, %c600) {kcert.stage = "s6_archived_conv_folds"} : (memref<752640xf32>, memref<480xf32>, memref<1881600xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s275, %ws_bn_13440_a_s7, %ws_bn_13440_b_s7, %c60) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s275, %ws_bn_13440_a_s7, %ws_bn_13440_b_s7, %s278, %s279, %ws_bn_60_var_s7, %c60) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_update_0(%s137, %s138, %s278, %ws_bn_60_var_s7, %c60) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_apply_0(%s275, %s278, %s279, %s4, %s5, %s280, %c1881600) {kcert.stage = "s8_archived_bn_apply"} : (memref<1881600xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<1881600xf32>, index) -> ()
    func.call @conv_folds_0(%s280, %s6, %s281, %c600) {kcert.stage = "s10_archived_conv_folds"} : (memref<1881600xf32>, memref<540xf32>, memref<1881600xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s281, %ws_bn_13440_a_s11, %ws_bn_13440_b_s11, %c60) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s281, %ws_bn_13440_a_s11, %ws_bn_13440_b_s11, %s284, %s285, %ws_bn_60_var_s11, %c60) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_update_0(%s140, %s141, %s284, %ws_bn_60_var_s11, %c60) {kcert.stage = "s11_archived_bn_stats_2"} : (memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_apply_1(%s281, %s284, %s285, %s7, %s8, %s283, %c1881600) {kcert.stage = "s12_archived_bn_apply"} : (memref<1881600xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<1881600xf32>, index) -> ()
    func.call @tensor_op_0(%s283, %s286, %c1881600) {kcert.stage = "s13_archived_elementwise"} : (memref<1881600xf32>, memref<1881600xf32>, index) -> ()
    func.call @conv_weight_replicate(%s9, %ws_conv_wrep_48000_s14, %c48000) {kcert.stage = "s14_archived_conv_grouped_gemm_0"} : (memref<4800xf32>, memref<48000xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_48000_s14, %s286, %s287, %c2400, %c3136, %c20) {kcert.stage = "s14_archived_conv_grouped_gemm_1"} : (memref<48000xf32>, memref<1881600xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s287, %ws_bn_53760_a_s15, %ws_bn_53760_b_s15, %c240) {kcert.stage = "s15_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s287, %ws_bn_53760_a_s15, %ws_bn_53760_b_s15, %s290, %s291, %ws_bn_240_var_s15, %c240) {kcert.stage = "s15_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s143, %s144, %s290, %ws_bn_240_var_s15, %c240) {kcert.stage = "s15_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_2(%s287, %s290, %s291, %s10, %s11, %s292, %c7526400) {kcert.stage = "s16_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s12, %ws_conv_wrep_57600_s18, %c57600) {kcert.stage = "s18_archived_conv_grouped_gemm_0"} : (memref<5760xf32>, memref<57600xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_57600_s18, %s273, %s293, %c2400, %c3136, %c24) {kcert.stage = "s18_archived_conv_grouped_gemm_1"} : (memref<57600xf32>, memref<752640xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s293, %ws_bn_53760_a_s19, %ws_bn_53760_b_s19, %c240) {kcert.stage = "s19_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s293, %ws_bn_53760_a_s19, %ws_bn_53760_b_s19, %s296, %s297, %ws_bn_240_var_s19, %c240) {kcert.stage = "s19_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s146, %s147, %s296, %ws_bn_240_var_s19, %c240) {kcert.stage = "s19_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_3(%s293, %s296, %s297, %s13, %s14, %s292, %c7526400) {kcert.stage = "s20_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_folds_1(%s292, %s15, %s298, %c600) {kcert.stage = "s22_archived_conv_folds"} : (memref<7526400xf32>, memref<4800xf32>, memref<1881600xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s298, %ws_bn_13440_a_s23, %ws_bn_13440_b_s23, %c60) {kcert.stage = "s23_archived_bn_stats_0"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s298, %ws_bn_13440_a_s23, %ws_bn_13440_b_s23, %s301, %s302, %ws_bn_60_var_s23, %c60) {kcert.stage = "s23_archived_bn_stats_1"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_update_0(%s149, %s150, %s301, %ws_bn_60_var_s23, %c60) {kcert.stage = "s23_archived_bn_stats_2"} : (memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_apply_0(%s298, %s301, %s302, %s16, %s17, %s303, %c1881600) {kcert.stage = "s24_archived_bn_apply"} : (memref<1881600xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<1881600xf32>, index) -> ()
    func.call @conv_folds_0(%s303, %s18, %s304, %c600) {kcert.stage = "s26_archived_conv_folds"} : (memref<1881600xf32>, memref<540xf32>, memref<1881600xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s304, %ws_bn_13440_a_s27, %ws_bn_13440_b_s27, %c60) {kcert.stage = "s27_archived_bn_stats_0"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s304, %ws_bn_13440_a_s27, %ws_bn_13440_b_s27, %s307, %s308, %ws_bn_60_var_s27, %c60) {kcert.stage = "s27_archived_bn_stats_1"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_update_0(%s152, %s153, %s307, %ws_bn_60_var_s27, %c60) {kcert.stage = "s27_archived_bn_stats_2"} : (memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_apply_1(%s304, %s307, %s308, %s19, %s20, %s306, %c1881600) {kcert.stage = "s28_archived_bn_apply"} : (memref<1881600xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<1881600xf32>, index) -> ()
    func.call @tensor_op_0(%s306, %s309, %c1881600) {kcert.stage = "s29_archived_elementwise"} : (memref<1881600xf32>, memref<1881600xf32>, index) -> ()
    func.call @conv_weight_replicate(%s21, %ws_conv_wrep_48000_s30, %c48000) {kcert.stage = "s30_archived_conv_grouped_gemm_0"} : (memref<4800xf32>, memref<48000xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_48000_s30, %s309, %s310, %c2400, %c3136, %c20) {kcert.stage = "s30_archived_conv_grouped_gemm_1"} : (memref<48000xf32>, memref<1881600xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s310, %ws_bn_53760_a_s31, %ws_bn_53760_b_s31, %c240) {kcert.stage = "s31_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s310, %ws_bn_53760_a_s31, %ws_bn_53760_b_s31, %s313, %s314, %ws_bn_240_var_s31, %c240) {kcert.stage = "s31_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s155, %s156, %s313, %ws_bn_240_var_s31, %c240) {kcert.stage = "s31_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_4(%s310, %s313, %s314, %s22, %s23, %s312, %c7526400) {kcert.stage = "s32_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @tensor_op_1(%s312, %s292, %s315, %c7526400) {kcert.stage = "s33_archived_elementwise"} : (memref<7526400xf32>, memref<7526400xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_folds_1(%s315, %s24, %s316, %c600) {kcert.stage = "s35_archived_conv_folds"} : (memref<7526400xf32>, memref<4800xf32>, memref<1881600xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s316, %ws_bn_13440_a_s36, %ws_bn_13440_b_s36, %c60) {kcert.stage = "s36_archived_bn_stats_0"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s316, %ws_bn_13440_a_s36, %ws_bn_13440_b_s36, %s319, %s320, %ws_bn_60_var_s36, %c60) {kcert.stage = "s36_archived_bn_stats_1"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_update_0(%s158, %s159, %s319, %ws_bn_60_var_s36, %c60) {kcert.stage = "s36_archived_bn_stats_2"} : (memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_apply_0(%s316, %s319, %s320, %s25, %s26, %s321, %c1881600) {kcert.stage = "s37_archived_bn_apply"} : (memref<1881600xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<1881600xf32>, index) -> ()
    func.call @conv_folds_0(%s321, %s27, %s322, %c600) {kcert.stage = "s39_archived_conv_folds"} : (memref<1881600xf32>, memref<540xf32>, memref<1881600xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s322, %ws_bn_13440_a_s40, %ws_bn_13440_b_s40, %c60) {kcert.stage = "s40_archived_bn_stats_0"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s322, %ws_bn_13440_a_s40, %ws_bn_13440_b_s40, %s325, %s326, %ws_bn_60_var_s40, %c60) {kcert.stage = "s40_archived_bn_stats_1"} : (memref<1881600xf32>, memref<13440xf32>, memref<13440xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_update_0(%s161, %s162, %s325, %ws_bn_60_var_s40, %c60) {kcert.stage = "s40_archived_bn_stats_2"} : (memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, index) -> ()
    func.call @bn_apply_1(%s322, %s325, %s326, %s28, %s29, %s324, %c1881600) {kcert.stage = "s41_archived_bn_apply"} : (memref<1881600xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<60xf32>, memref<1881600xf32>, index) -> ()
    func.call @tensor_op_0(%s324, %s327, %c1881600) {kcert.stage = "s42_archived_elementwise"} : (memref<1881600xf32>, memref<1881600xf32>, index) -> ()
    func.call @conv_weight_replicate(%s30, %ws_conv_wrep_48000_s43, %c48000) {kcert.stage = "s43_archived_conv_grouped_gemm_0"} : (memref<4800xf32>, memref<48000xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_48000_s43, %s327, %s328, %c2400, %c3136, %c20) {kcert.stage = "s43_archived_conv_grouped_gemm_1"} : (memref<48000xf32>, memref<1881600xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s328, %ws_bn_53760_a_s44, %ws_bn_53760_b_s44, %c240) {kcert.stage = "s44_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s328, %ws_bn_53760_a_s44, %ws_bn_53760_b_s44, %s331, %s332, %ws_bn_240_var_s44, %c240) {kcert.stage = "s44_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s164, %s165, %s331, %ws_bn_240_var_s44, %c240) {kcert.stage = "s44_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_4(%s328, %s331, %s332, %s31, %s32, %s330, %c7526400) {kcert.stage = "s45_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @tensor_op_1(%s330, %s315, %s333, %c7526400) {kcert.stage = "s46_archived_elementwise"} : (memref<7526400xf32>, memref<7526400xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s33, %ws_conv_wrep_96000_s48, %c96000) {kcert.stage = "s48_archived_conv_grouped_gemm_0"} : (memref<9600xf32>, memref<96000xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_96000_s48, %s333, %s334, %c1200, %c3136, %c80) {kcert.stage = "s48_archived_conv_grouped_gemm_1"} : (memref<96000xf32>, memref<7526400xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s334, %ws_bn_26880_a_s49, %ws_bn_26880_b_s49, %c120) {kcert.stage = "s49_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s334, %ws_bn_26880_a_s49, %ws_bn_26880_b_s49, %s337, %s338, %ws_bn_120_var_s49, %c120) {kcert.stage = "s49_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s167, %s168, %s337, %ws_bn_120_var_s49, %c120) {kcert.stage = "s49_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s334, %s337, %s338, %s34, %s35, %s339, %c3763200) {kcert.stage = "s50_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s339, %s36, %s340, %c1200) {kcert.stage = "s52_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s340, %ws_bn_26880_a_s53, %ws_bn_26880_b_s53, %c120) {kcert.stage = "s53_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s340, %ws_bn_26880_a_s53, %ws_bn_26880_b_s53, %s343, %s344, %ws_bn_120_var_s53, %c120) {kcert.stage = "s53_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s170, %s171, %s343, %ws_bn_120_var_s53, %c120) {kcert.stage = "s53_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s340, %s343, %s344, %s37, %s38, %s342, %c3763200) {kcert.stage = "s54_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s342, %s345, %c3763200) {kcert.stage = "s55_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s39, %ws_conv_wrep_192000_s56, %c192000) {kcert.stage = "s56_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s56, %s345, %s346, %c4800, %c3136, %c40) {kcert.stage = "s56_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s346, %ws_bn_107520_a_s57, %ws_bn_107520_b_s57, %c480) {kcert.stage = "s57_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s346, %ws_bn_107520_a_s57, %ws_bn_107520_b_s57, %s349, %s350, %ws_bn_480_var_s57, %c480) {kcert.stage = "s57_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s173, %s174, %s349, %ws_bn_480_var_s57, %c480) {kcert.stage = "s57_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_7(%s346, %s349, %s350, %s40, %s41, %s351, %c15052800) {kcert.stage = "s58_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_0, %sv_s352_0, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_0"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_752640, %sv_s352_1505280, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_1"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_1505280, %sv_s352_3010560, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_2"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_2257920, %sv_s352_4515840, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_3"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_3010560, %sv_s352_6021120, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_4"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_3763200, %sv_s352_7526400, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_5"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_4515840, %sv_s352_9031680, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_6"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_5268480, %sv_s352_10536960, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_7"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_6021120, %sv_s352_12042240, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_8"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_gemm_3(%s42, %sv_s333_6773760, %sv_s352_13547520, %c480, %c3136, %c240) {kcert.stage = "s60_archived_conv_grouped_gemm_9"} : (memref<115200xf32>, memref<752640xf32, strided<[1], offset: ?>>, memref<1505280xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s352, %ws_bn_107520_a_s61, %ws_bn_107520_b_s61, %c480) {kcert.stage = "s61_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s352, %ws_bn_107520_a_s61, %ws_bn_107520_b_s61, %s355, %s356, %ws_bn_480_var_s61, %c480) {kcert.stage = "s61_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s176, %s177, %s355, %ws_bn_480_var_s61, %c480) {kcert.stage = "s61_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_8(%s352, %s355, %s356, %s43, %s44, %s351, %c15052800) {kcert.stage = "s62_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s45, %ws_conv_wrep_192000_s64, %c192000) {kcert.stage = "s64_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_192000_s64, %s351, %s357, %c1200, %c3136, %c160) {kcert.stage = "s64_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<15052800xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s357, %ws_bn_26880_a_s65, %ws_bn_26880_b_s65, %c120) {kcert.stage = "s65_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s357, %ws_bn_26880_a_s65, %ws_bn_26880_b_s65, %s360, %s361, %ws_bn_120_var_s65, %c120) {kcert.stage = "s65_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s179, %s180, %s360, %ws_bn_120_var_s65, %c120) {kcert.stage = "s65_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s357, %s360, %s361, %s46, %s47, %s362, %c3763200) {kcert.stage = "s66_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s362, %s48, %s363, %c1200) {kcert.stage = "s68_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s363, %ws_bn_26880_a_s69, %ws_bn_26880_b_s69, %c120) {kcert.stage = "s69_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s363, %ws_bn_26880_a_s69, %ws_bn_26880_b_s69, %s366, %s367, %ws_bn_120_var_s69, %c120) {kcert.stage = "s69_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s182, %s183, %s366, %ws_bn_120_var_s69, %c120) {kcert.stage = "s69_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s363, %s366, %s367, %s49, %s50, %s365, %c3763200) {kcert.stage = "s70_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s365, %s368, %c3763200) {kcert.stage = "s71_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s51, %ws_conv_wrep_192000_s72, %c192000) {kcert.stage = "s72_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s72, %s368, %s369, %c4800, %c3136, %c40) {kcert.stage = "s72_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s369, %ws_bn_107520_a_s73, %ws_bn_107520_b_s73, %c480) {kcert.stage = "s73_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s369, %ws_bn_107520_a_s73, %ws_bn_107520_b_s73, %s372, %s373, %ws_bn_480_var_s73, %c480) {kcert.stage = "s73_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s185, %s186, %s372, %ws_bn_480_var_s73, %c480) {kcert.stage = "s73_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_9(%s369, %s372, %s373, %s52, %s53, %s371, %c15052800) {kcert.stage = "s74_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @tensor_op_3(%s371, %s351, %s374, %c15052800) {kcert.stage = "s75_archived_elementwise"} : (memref<15052800xf32>, memref<15052800xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s54, %ws_conv_wrep_192000_s77, %c192000) {kcert.stage = "s77_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_192000_s77, %s374, %s375, %c1200, %c3136, %c160) {kcert.stage = "s77_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<15052800xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s375, %ws_bn_26880_a_s78, %ws_bn_26880_b_s78, %c120) {kcert.stage = "s78_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s375, %ws_bn_26880_a_s78, %ws_bn_26880_b_s78, %s378, %s379, %ws_bn_120_var_s78, %c120) {kcert.stage = "s78_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s188, %s189, %s378, %ws_bn_120_var_s78, %c120) {kcert.stage = "s78_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s375, %s378, %s379, %s55, %s56, %s380, %c3763200) {kcert.stage = "s79_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s380, %s57, %s381, %c1200) {kcert.stage = "s81_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s381, %ws_bn_26880_a_s82, %ws_bn_26880_b_s82, %c120) {kcert.stage = "s82_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s381, %ws_bn_26880_a_s82, %ws_bn_26880_b_s82, %s384, %s385, %ws_bn_120_var_s82, %c120) {kcert.stage = "s82_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s191, %s192, %s384, %ws_bn_120_var_s82, %c120) {kcert.stage = "s82_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s381, %s384, %s385, %s58, %s59, %s383, %c3763200) {kcert.stage = "s83_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s383, %s386, %c3763200) {kcert.stage = "s84_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s60, %ws_conv_wrep_192000_s85, %c192000) {kcert.stage = "s85_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s85, %s386, %s387, %c4800, %c3136, %c40) {kcert.stage = "s85_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s387, %ws_bn_107520_a_s86, %ws_bn_107520_b_s86, %c480) {kcert.stage = "s86_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s387, %ws_bn_107520_a_s86, %ws_bn_107520_b_s86, %s390, %s391, %ws_bn_480_var_s86, %c480) {kcert.stage = "s86_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s194, %s195, %s390, %ws_bn_480_var_s86, %c480) {kcert.stage = "s86_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_9(%s387, %s390, %s391, %s61, %s62, %s389, %c15052800) {kcert.stage = "s87_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @tensor_op_3(%s389, %s374, %s392, %c15052800) {kcert.stage = "s88_archived_elementwise"} : (memref<15052800xf32>, memref<15052800xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s63, %ws_conv_wrep_192000_s90, %c192000) {kcert.stage = "s90_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_192000_s90, %s392, %s393, %c1200, %c3136, %c160) {kcert.stage = "s90_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<15052800xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s393, %ws_bn_26880_a_s91, %ws_bn_26880_b_s91, %c120) {kcert.stage = "s91_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s393, %ws_bn_26880_a_s91, %ws_bn_26880_b_s91, %s396, %s397, %ws_bn_120_var_s91, %c120) {kcert.stage = "s91_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s197, %s198, %s396, %ws_bn_120_var_s91, %c120) {kcert.stage = "s91_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s393, %s396, %s397, %s64, %s65, %s398, %c3763200) {kcert.stage = "s92_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s398, %s66, %s399, %c1200) {kcert.stage = "s94_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s399, %ws_bn_26880_a_s95, %ws_bn_26880_b_s95, %c120) {kcert.stage = "s95_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s399, %ws_bn_26880_a_s95, %ws_bn_26880_b_s95, %s402, %s403, %ws_bn_120_var_s95, %c120) {kcert.stage = "s95_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s200, %s201, %s402, %ws_bn_120_var_s95, %c120) {kcert.stage = "s95_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s399, %s402, %s403, %s67, %s68, %s401, %c3763200) {kcert.stage = "s96_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s401, %s404, %c3763200) {kcert.stage = "s97_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s69, %ws_conv_wrep_192000_s98, %c192000) {kcert.stage = "s98_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s98, %s404, %s405, %c4800, %c3136, %c40) {kcert.stage = "s98_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s405, %ws_bn_107520_a_s99, %ws_bn_107520_b_s99, %c480) {kcert.stage = "s99_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s405, %ws_bn_107520_a_s99, %ws_bn_107520_b_s99, %s408, %s409, %ws_bn_480_var_s99, %c480) {kcert.stage = "s99_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s203, %s204, %s408, %ws_bn_480_var_s99, %c480) {kcert.stage = "s99_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_9(%s405, %s408, %s409, %s70, %s71, %s407, %c15052800) {kcert.stage = "s100_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @tensor_op_3(%s407, %s392, %s410, %c15052800) {kcert.stage = "s101_archived_elementwise"} : (memref<15052800xf32>, memref<15052800xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s72, %ws_conv_wrep_192000_s103, %c192000) {kcert.stage = "s103_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_192000_s103, %s410, %s411, %c1200, %c3136, %c160) {kcert.stage = "s103_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<15052800xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s411, %ws_bn_26880_a_s104, %ws_bn_26880_b_s104, %c120) {kcert.stage = "s104_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s411, %ws_bn_26880_a_s104, %ws_bn_26880_b_s104, %s414, %s415, %ws_bn_120_var_s104, %c120) {kcert.stage = "s104_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s206, %s207, %s414, %ws_bn_120_var_s104, %c120) {kcert.stage = "s104_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s411, %s414, %s415, %s73, %s74, %s416, %c3763200) {kcert.stage = "s105_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s416, %s75, %s417, %c1200) {kcert.stage = "s107_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s417, %ws_bn_26880_a_s108, %ws_bn_26880_b_s108, %c120) {kcert.stage = "s108_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s417, %ws_bn_26880_a_s108, %ws_bn_26880_b_s108, %s420, %s421, %ws_bn_120_var_s108, %c120) {kcert.stage = "s108_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s209, %s210, %s420, %ws_bn_120_var_s108, %c120) {kcert.stage = "s108_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s417, %s420, %s421, %s76, %s77, %s419, %c3763200) {kcert.stage = "s109_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s419, %s422, %c3763200) {kcert.stage = "s110_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s78, %ws_conv_wrep_192000_s111, %c192000) {kcert.stage = "s111_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s111, %s422, %s423, %c4800, %c3136, %c40) {kcert.stage = "s111_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s423, %ws_bn_107520_a_s112, %ws_bn_107520_b_s112, %c480) {kcert.stage = "s112_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s423, %ws_bn_107520_a_s112, %ws_bn_107520_b_s112, %s426, %s427, %ws_bn_480_var_s112, %c480) {kcert.stage = "s112_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s212, %s213, %s426, %ws_bn_480_var_s112, %c480) {kcert.stage = "s112_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_9(%s423, %s426, %s427, %s79, %s80, %s425, %c15052800) {kcert.stage = "s113_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @tensor_op_3(%s425, %s410, %s428, %c15052800) {kcert.stage = "s114_archived_elementwise"} : (memref<15052800xf32>, memref<15052800xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s81, %ws_conv_wrep_192000_s116, %c192000) {kcert.stage = "s116_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_192000_s116, %s428, %s429, %c1200, %c3136, %c160) {kcert.stage = "s116_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<15052800xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s429, %ws_bn_26880_a_s117, %ws_bn_26880_b_s117, %c120) {kcert.stage = "s117_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s429, %ws_bn_26880_a_s117, %ws_bn_26880_b_s117, %s432, %s433, %ws_bn_120_var_s117, %c120) {kcert.stage = "s117_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s215, %s216, %s432, %ws_bn_120_var_s117, %c120) {kcert.stage = "s117_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s429, %s432, %s433, %s82, %s83, %s434, %c3763200) {kcert.stage = "s118_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s434, %s84, %s435, %c1200) {kcert.stage = "s120_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s435, %ws_bn_26880_a_s121, %ws_bn_26880_b_s121, %c120) {kcert.stage = "s121_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s435, %ws_bn_26880_a_s121, %ws_bn_26880_b_s121, %s438, %s439, %ws_bn_120_var_s121, %c120) {kcert.stage = "s121_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s218, %s219, %s438, %ws_bn_120_var_s121, %c120) {kcert.stage = "s121_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s435, %s438, %s439, %s85, %s86, %s437, %c3763200) {kcert.stage = "s122_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s437, %s440, %c3763200) {kcert.stage = "s123_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s87, %ws_conv_wrep_192000_s124, %c192000) {kcert.stage = "s124_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s124, %s440, %s441, %c4800, %c3136, %c40) {kcert.stage = "s124_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s441, %ws_bn_107520_a_s125, %ws_bn_107520_b_s125, %c480) {kcert.stage = "s125_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s441, %ws_bn_107520_a_s125, %ws_bn_107520_b_s125, %s444, %s445, %ws_bn_480_var_s125, %c480) {kcert.stage = "s125_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s221, %s222, %s444, %ws_bn_480_var_s125, %c480) {kcert.stage = "s125_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_9(%s441, %s444, %s445, %s88, %s89, %s443, %c15052800) {kcert.stage = "s126_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @tensor_op_3(%s443, %s428, %s446, %c15052800) {kcert.stage = "s127_archived_elementwise"} : (memref<15052800xf32>, memref<15052800xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s90, %ws_conv_wrep_192000_s129, %c192000) {kcert.stage = "s129_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_192000_s129, %s446, %s447, %c1200, %c3136, %c160) {kcert.stage = "s129_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<15052800xf32>, memref<3763200xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s447, %ws_bn_26880_a_s130, %ws_bn_26880_b_s130, %c120) {kcert.stage = "s130_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s447, %ws_bn_26880_a_s130, %ws_bn_26880_b_s130, %s450, %s451, %ws_bn_120_var_s130, %c120) {kcert.stage = "s130_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s224, %s225, %s450, %ws_bn_120_var_s130, %c120) {kcert.stage = "s130_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_5(%s447, %s450, %s451, %s91, %s92, %s452, %c3763200) {kcert.stage = "s131_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_folds_2(%s452, %s93, %s453, %c1200) {kcert.stage = "s133_archived_conv_folds"} : (memref<3763200xf32>, memref<1080xf32>, memref<3763200xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s453, %ws_bn_26880_a_s134, %ws_bn_26880_b_s134, %c120) {kcert.stage = "s134_archived_bn_stats_0"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s453, %ws_bn_26880_a_s134, %ws_bn_26880_b_s134, %s456, %s457, %ws_bn_120_var_s134, %c120) {kcert.stage = "s134_archived_bn_stats_1"} : (memref<3763200xf32>, memref<26880xf32>, memref<26880xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_update_2(%s227, %s228, %s456, %ws_bn_120_var_s134, %c120) {kcert.stage = "s134_archived_bn_stats_2"} : (memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_6(%s453, %s456, %s457, %s94, %s95, %s455, %c3763200) {kcert.stage = "s135_archived_bn_apply"} : (memref<3763200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<3763200xf32>, index) -> ()
    func.call @tensor_op_2(%s455, %s458, %c3763200) {kcert.stage = "s136_archived_elementwise"} : (memref<3763200xf32>, memref<3763200xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s96, %ws_conv_wrep_192000_s137, %c192000) {kcert.stage = "s137_archived_conv_grouped_gemm_0"} : (memref<19200xf32>, memref<192000xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_192000_s137, %s458, %s459, %c4800, %c3136, %c40) {kcert.stage = "s137_archived_conv_grouped_gemm_1"} : (memref<192000xf32>, memref<3763200xf32>, memref<15052800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s459, %ws_bn_107520_a_s138, %ws_bn_107520_b_s138, %c480) {kcert.stage = "s138_archived_bn_stats_0"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s459, %ws_bn_107520_a_s138, %ws_bn_107520_b_s138, %s462, %s463, %ws_bn_480_var_s138, %c480) {kcert.stage = "s138_archived_bn_stats_1"} : (memref<15052800xf32>, memref<107520xf32>, memref<107520xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update_3(%s230, %s231, %s462, %ws_bn_480_var_s138, %c480) {kcert.stage = "s138_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_9(%s459, %s462, %s463, %s97, %s98, %s461, %c15052800) {kcert.stage = "s139_archived_bn_apply"} : (memref<15052800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<15052800xf32>, index) -> ()
    func.call @tensor_op_3(%s461, %s446, %s464, %c15052800) {kcert.stage = "s140_archived_elementwise"} : (memref<15052800xf32>, memref<15052800xf32>, memref<15052800xf32>, index) -> ()
    func.call @conv_weight_replicate_3(%s99, %ws_conv_wrep_384000_s142, %c384000) {kcert.stage = "s142_archived_conv_grouped_gemm_0"} : (memref<38400xf32>, memref<384000xf32>, index) -> ()
    func.call @conv_grouped_gemm_5(%ws_conv_wrep_384000_s142, %s464, %s465, %c2400, %c3136, %c160) {kcert.stage = "s142_archived_conv_grouped_gemm_1"} : (memref<384000xf32>, memref<15052800xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s465, %ws_bn_53760_a_s143, %ws_bn_53760_b_s143, %c240) {kcert.stage = "s143_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s465, %ws_bn_53760_a_s143, %ws_bn_53760_b_s143, %s468, %s469, %ws_bn_240_var_s143, %c240) {kcert.stage = "s143_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s233, %s234, %s468, %ws_bn_240_var_s143, %c240) {kcert.stage = "s143_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_2(%s465, %s468, %s469, %s100, %s101, %s470, %c7526400) {kcert.stage = "s144_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_folds_3(%s470, %s102, %s471, %c2400) {kcert.stage = "s146_archived_conv_folds"} : (memref<7526400xf32>, memref<2160xf32>, memref<7526400xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s471, %ws_bn_53760_a_s147, %ws_bn_53760_b_s147, %c240) {kcert.stage = "s147_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s471, %ws_bn_53760_a_s147, %ws_bn_53760_b_s147, %s474, %s475, %ws_bn_240_var_s147, %c240) {kcert.stage = "s147_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s236, %s237, %s474, %ws_bn_240_var_s147, %c240) {kcert.stage = "s147_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_4(%s471, %s474, %s475, %s103, %s104, %s473, %c7526400) {kcert.stage = "s148_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @tensor_op_4(%s473, %s476, %c7526400) {kcert.stage = "s149_archived_elementwise"} : (memref<7526400xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s105, %ws_conv_wrep_768000_s150, %c768000) {kcert.stage = "s150_archived_conv_grouped_gemm_0"} : (memref<76800xf32>, memref<768000xf32>, index) -> ()
    func.call @conv_grouped_gemm_6(%ws_conv_wrep_768000_s150, %s476, %s477, %c9600, %c3136, %c80) {kcert.stage = "s150_archived_conv_grouped_gemm_1"} : (memref<768000xf32>, memref<7526400xf32>, memref<30105600xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s477, %ws_bn_122880_a_s151, %ws_bn_122880_b_s151, %c960) {kcert.stage = "s151_archived_bn_stats_0"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s477, %ws_bn_122880_a_s151, %ws_bn_122880_b_s151, %s480, %s481, %ws_bn_960_var_s151, %c960) {kcert.stage = "s151_archived_bn_stats_1"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_update_4(%s239, %s240, %s480, %ws_bn_960_var_s151, %c960) {kcert.stage = "s151_archived_bn_stats_2"} : (memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_10(%s477, %s480, %s481, %s106, %s107, %s482, %c30105600) {kcert.stage = "s152_archived_bn_apply"} : (memref<30105600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<30105600xf32>, index) -> ()
    func.call @conv_weight_replicate_5(%s108, %ws_conv_wrep_4608000_s154, %c4608000) {kcert.stage = "s154_archived_conv_grouped_gemm_0"} : (memref<460800xf32>, memref<4608000xf32>, index) -> ()
    func.call @conv_grouped_gemm_7(%ws_conv_wrep_4608000_s154, %s464, %s483, %c9600, %c3136, %c480) {kcert.stage = "s154_archived_conv_grouped_gemm_1"} : (memref<4608000xf32>, memref<15052800xf32>, memref<30105600xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s483, %ws_bn_122880_a_s155, %ws_bn_122880_b_s155, %c960) {kcert.stage = "s155_archived_bn_stats_0"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s483, %ws_bn_122880_a_s155, %ws_bn_122880_b_s155, %s486, %s487, %ws_bn_960_var_s155, %c960) {kcert.stage = "s155_archived_bn_stats_1"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_update_4(%s242, %s243, %s486, %ws_bn_960_var_s155, %c960) {kcert.stage = "s155_archived_bn_stats_2"} : (memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_11(%s483, %s486, %s487, %s109, %s110, %s482, %c30105600) {kcert.stage = "s156_archived_bn_apply"} : (memref<30105600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<30105600xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s111, %ws_conv_wrep_768000_s158, %c768000) {kcert.stage = "s158_archived_conv_grouped_gemm_0"} : (memref<76800xf32>, memref<768000xf32>, index) -> ()
    func.call @conv_grouped_gemm_8(%ws_conv_wrep_768000_s158, %s482, %s488, %c2400, %c3136, %c320) {kcert.stage = "s158_archived_conv_grouped_gemm_1"} : (memref<768000xf32>, memref<30105600xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s488, %ws_bn_53760_a_s159, %ws_bn_53760_b_s159, %c240) {kcert.stage = "s159_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s488, %ws_bn_53760_a_s159, %ws_bn_53760_b_s159, %s491, %s492, %ws_bn_240_var_s159, %c240) {kcert.stage = "s159_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s245, %s246, %s491, %ws_bn_240_var_s159, %c240) {kcert.stage = "s159_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_2(%s488, %s491, %s492, %s112, %s113, %s493, %c7526400) {kcert.stage = "s160_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_folds_3(%s493, %s114, %s494, %c2400) {kcert.stage = "s162_archived_conv_folds"} : (memref<7526400xf32>, memref<2160xf32>, memref<7526400xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s494, %ws_bn_53760_a_s163, %ws_bn_53760_b_s163, %c240) {kcert.stage = "s163_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s494, %ws_bn_53760_a_s163, %ws_bn_53760_b_s163, %s497, %s498, %ws_bn_240_var_s163, %c240) {kcert.stage = "s163_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s248, %s249, %s497, %ws_bn_240_var_s163, %c240) {kcert.stage = "s163_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_4(%s494, %s497, %s498, %s115, %s116, %s496, %c7526400) {kcert.stage = "s164_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @tensor_op_4(%s496, %s499, %c7526400) {kcert.stage = "s165_archived_elementwise"} : (memref<7526400xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s117, %ws_conv_wrep_768000_s166, %c768000) {kcert.stage = "s166_archived_conv_grouped_gemm_0"} : (memref<76800xf32>, memref<768000xf32>, index) -> ()
    func.call @conv_grouped_gemm_6(%ws_conv_wrep_768000_s166, %s499, %s500, %c9600, %c3136, %c80) {kcert.stage = "s166_archived_conv_grouped_gemm_1"} : (memref<768000xf32>, memref<7526400xf32>, memref<30105600xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s500, %ws_bn_122880_a_s167, %ws_bn_122880_b_s167, %c960) {kcert.stage = "s167_archived_bn_stats_0"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s500, %ws_bn_122880_a_s167, %ws_bn_122880_b_s167, %s503, %s504, %ws_bn_960_var_s167, %c960) {kcert.stage = "s167_archived_bn_stats_1"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_update_4(%s251, %s252, %s503, %ws_bn_960_var_s167, %c960) {kcert.stage = "s167_archived_bn_stats_2"} : (memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_12(%s500, %s503, %s504, %s118, %s119, %s502, %c30105600) {kcert.stage = "s168_archived_bn_apply"} : (memref<30105600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<30105600xf32>, index) -> ()
    func.call @tensor_op_5(%s502, %s482, %s505, %c30105600) {kcert.stage = "s169_archived_elementwise"} : (memref<30105600xf32>, memref<30105600xf32>, memref<30105600xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s120, %ws_conv_wrep_768000_s171, %c768000) {kcert.stage = "s171_archived_conv_grouped_gemm_0"} : (memref<76800xf32>, memref<768000xf32>, index) -> ()
    func.call @conv_grouped_gemm_8(%ws_conv_wrep_768000_s171, %s505, %s506, %c2400, %c3136, %c320) {kcert.stage = "s171_archived_conv_grouped_gemm_1"} : (memref<768000xf32>, memref<30105600xf32>, memref<7526400xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s506, %ws_bn_53760_a_s172, %ws_bn_53760_b_s172, %c240) {kcert.stage = "s172_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s506, %ws_bn_53760_a_s172, %ws_bn_53760_b_s172, %s509, %s510, %ws_bn_240_var_s172, %c240) {kcert.stage = "s172_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s254, %s255, %s509, %ws_bn_240_var_s172, %c240) {kcert.stage = "s172_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_2(%s506, %s509, %s510, %s121, %s122, %s511, %c7526400) {kcert.stage = "s173_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_folds_3(%s511, %s123, %s512, %c2400) {kcert.stage = "s175_archived_conv_folds"} : (memref<7526400xf32>, memref<2160xf32>, memref<7526400xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s512, %ws_bn_53760_a_s176, %ws_bn_53760_b_s176, %c240) {kcert.stage = "s176_archived_bn_stats_0"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s512, %ws_bn_53760_a_s176, %ws_bn_53760_b_s176, %s515, %s516, %ws_bn_240_var_s176, %c240) {kcert.stage = "s176_archived_bn_stats_1"} : (memref<7526400xf32>, memref<53760xf32>, memref<53760xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_update_1(%s257, %s258, %s515, %ws_bn_240_var_s176, %c240) {kcert.stage = "s176_archived_bn_stats_2"} : (memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, index) -> ()
    func.call @bn_apply_4(%s512, %s515, %s516, %s124, %s125, %s514, %c7526400) {kcert.stage = "s177_archived_bn_apply"} : (memref<7526400xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<240xf32>, memref<7526400xf32>, index) -> ()
    func.call @tensor_op_4(%s514, %s517, %c7526400) {kcert.stage = "s178_archived_elementwise"} : (memref<7526400xf32>, memref<7526400xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s126, %ws_conv_wrep_768000_s179, %c768000) {kcert.stage = "s179_archived_conv_grouped_gemm_0"} : (memref<76800xf32>, memref<768000xf32>, index) -> ()
    func.call @conv_grouped_gemm_6(%ws_conv_wrep_768000_s179, %s517, %s518, %c9600, %c3136, %c80) {kcert.stage = "s179_archived_conv_grouped_gemm_1"} : (memref<768000xf32>, memref<7526400xf32>, memref<30105600xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s518, %ws_bn_122880_a_s180, %ws_bn_122880_b_s180, %c960) {kcert.stage = "s180_archived_bn_stats_0"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s518, %ws_bn_122880_a_s180, %ws_bn_122880_b_s180, %s521, %s522, %ws_bn_960_var_s180, %c960) {kcert.stage = "s180_archived_bn_stats_1"} : (memref<30105600xf32>, memref<122880xf32>, memref<122880xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_update_4(%s260, %s261, %s521, %ws_bn_960_var_s180, %c960) {kcert.stage = "s180_archived_bn_stats_2"} : (memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, index) -> ()
    func.call @bn_apply_12(%s518, %s521, %s522, %s127, %s128, %s520, %c30105600) {kcert.stage = "s181_archived_bn_apply"} : (memref<30105600xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<960xf32>, memref<30105600xf32>, index) -> ()
    func.call @tensor_op_5(%s520, %s505, %s523, %c30105600) {kcert.stage = "s182_archived_elementwise"} : (memref<30105600xf32>, memref<30105600xf32>, memref<30105600xf32>, index) -> ()
    func.call @conv_weight_replicate_6(%s129, %ws_conv_wrep_9830400_s184, %c9830400) {kcert.stage = "s184_archived_conv_grouped_gemm_0"} : (memref<983040xf32>, memref<9830400xf32>, index) -> ()
    func.call @conv_grouped_gemm_9(%ws_conv_wrep_9830400_s184, %s523, %s524, %c10240, %c3136, %c960) {kcert.stage = "s184_archived_conv_grouped_gemm_1"} : (memref<9830400xf32>, memref<30105600xf32>, memref<32112640xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_5(%s524, %ws_bn_131072_a_s185, %ws_bn_131072_b_s185, %c1024) {kcert.stage = "s185_archived_bn_stats_0"} : (memref<32112640xf32>, memref<131072xf32>, memref<131072xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s524, %ws_bn_131072_a_s185, %ws_bn_131072_b_s185, %s527, %s528, %ws_bn_1024_var_s185, %c1024) {kcert.stage = "s185_archived_bn_stats_1"} : (memref<32112640xf32>, memref<131072xf32>, memref<131072xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_update_5(%s263, %s264, %s527, %ws_bn_1024_var_s185, %c1024) {kcert.stage = "s185_archived_bn_stats_2"} : (memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s524, %s527, %s528, %s130, %s131, %s529, %c32112640) {kcert.stage = "s186_archived_bn_apply"} : (memref<32112640xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<32112640xf32>, index) -> ()
    func.call @pool_0(%s529, %s530, %c10) {kcert.stage = "s188_archived_pool"} : (memref<32112640xf32>, memref<10240xf32>, index) -> ()
    func.call @l3_addmm(%s530, %s132, %s531, %s133, %c10, %c1000, %c1024) {kcert.stage = "s189_archived_gemm_tiles"} : (memref<10240xf32>, memref<1024000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_s2d_input(%x: memref<1505280xf32>, %y: memref<1532280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c113 = arith.constant 113 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c225 = arith.constant 225 : index
    %c223 = arith.constant 223 : index
    %c224 = arith.constant 224 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %j = arith.remui %i, %c113 : index
      %r1 = arith.divui %i, %c113 : index
      %ii = arith.remui %r1, %c113 : index
      %r2 = arith.divui %r1, %c113 : index
      %pw = arith.remui %r2, %c2 : index
      %r3 = arith.divui %r2, %c2 : index
      %ph = arith.remui %r3, %c2 : index
      %bc = arith.divui %r3, %c2 : index
      %hs = arith.muli %ii, %c2 : index
      %hh = arith.addi %hs, %ph : index
      %ws = arith.muli %j, %c2 : index
      %ww = arith.addi %ws, %pw : index
      %loh = arith.cmpi uge, %hh, %c1 : index
      %hih = arith.cmpi ult, %hh, %c225 : index
      %inh = arith.andi %loh, %hih : i1
      %sh = arith.addi %hh, %c223 : index
      %ch = arith.remui %sh, %c224 : index
      %low = arith.cmpi uge, %ww, %c1 : index
      %hiw = arith.cmpi ult, %ww, %c225 : index
      %inw = arith.andi %low, %hiw : i1
      %sw = arith.addi %ww, %c223 : index
      %cw = arith.remui %sw, %c224 : index
      %inside = arith.andi %inh, %inw : i1
      %chan = arith.muli %bc, %c50176 : index
      %rowo = arith.muli %ch, %c224 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %cw : index
      %xl = memref.load %x[%address] : memref<1505280xf32>
      %xv = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xv, %y[%i] : memref<1532280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_s2d_weight(%w: memref<648xf32>, %out: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c9 = arith.constant 9 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %kj = arith.remui %i, %c2 : index
      %r1 = arith.divui %i, %c2 : index
      %ki = arith.remui %r1, %c2 : index
      %r2 = arith.divui %r1, %c2 : index
      %pw = arith.remui %r2, %c2 : index
      %r3 = arith.divui %r2, %c2 : index
      %ph = arith.remui %r3, %c2 : index
      %occ = arith.divui %r3, %c2 : index
      %ks = arith.muli %ki, %c2 : index
      %kh = arith.addi %ks, %ph : index
      %ls = arith.muli %kj, %c2 : index
      %kw = arith.addi %ls, %pw : index
      %inh = arith.cmpi ult, %kh, %c3 : index
      %inw = arith.cmpi ult, %kw, %c3 : index
      %inside = arith.andi %inh, %inw : i1
      %ch = arith.remui %kh, %c3 : index
      %cw = arith.remui %kw, %c3 : index
      %a0 = arith.muli %occ, %c9 : index
      %a1 = arith.muli %ch, %c3 : index
      %a2 = arith.addi %a0, %a1 : index
      %address = arith.addi %a2, %cw : index
      %wl = memref.load %w[%address] : memref<648xf32>
      %wv = arith.select %inside, %wl, %f00000000 : f32
      memref.store %wv, %out[%i] : memref<1152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<1532280xf32>, %weight: memref<1152xf32>, %output: memref<3010560xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 24 : index
    %plane = arith.constant 12769 : index
    %batch_stride = arith.constant 153228 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 48 : index
    %taps = arith.constant 4 : index
    %kernel_w = arith.constant 2 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 113 : index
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
          %x = memref.load %input[%address] : memref<1532280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1152xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %buf18: memref<1xi64>, %buf19: memref<1xi64>, %buf20: memref<1xi64>, %buf21: memref<1xi64>, %buf22: memref<1xi64>, %buf23: memref<1xi64>, %buf24: memref<1xi64>, %buf25: memref<1xi64>, %buf26: memref<1xi64>, %buf27: memref<1xi64>, %buf28: memref<1xi64>, %buf29: memref<1xi64>, %buf30: memref<1xi64>, %buf31: memref<1xi64>, %buf32: memref<1xi64>, %buf33: memref<1xi64>, %buf34: memref<1xi64>, %buf35: memref<1xi64>, %buf36: memref<1xi64>, %buf37: memref<1xi64>, %buf38: memref<1xi64>, %buf39: memref<1xi64>, %buf40: memref<1xi64>, %buf41: memref<1xi64>, %buf42: memref<1xi64>, %buf43: memref<1xi64>, %count: index) {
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
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<3010560xf32>, %partial: memref<12288xf32>, %partial2: memref<12288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 301056 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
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
        memref.store %t, %partial[%out_index] : memref<12288xf32>
        memref.store %t2, %partial2[%out_index] : memref<12288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<3010560xf32>, %partial: memref<12288xf32>, %partial2: memref<12288xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %variance: memref<24xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<3010560xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<12288xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<12288xf32>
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
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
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

  func.func @bn_apply(%x: memref<3010560xf32>, %save_mean: memref<24xf32>, %save_invstd: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %y: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 24 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<3010560xf32>
      %mean = memref.load %save_mean[%channel] : memref<24xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<24xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<24xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<24xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<3010560xf32>, %output: memref<752640xf32>, %count: index) {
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
          %loaded = memref.load %input[%address] : memref<3010560xf32>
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
        memref.store %result, %output[%out_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds(%input: memref<752640xf32>, %weight: memref<480xf32>, %output: memref<1881600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c60 = arith.constant 60 : index
    %c20 = arith.constant 20 : index
    %c75264 = arith.constant 75264 : index
    %c25088 = arith.constant 25088 : index
    %c8 = arith.constant 8 : index
    %c3136 = arith.constant 3136 : index
    %c56 = arith.constant 56 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c60 : index
      %channel = arith.remui %r, %c60 : index
      %group = arith.divui %channel, %c20 : index
      %bbase = arith.muli %batch, %c75264 : index
      %gbase = arith.muli %group, %c25088 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c8 : index
      %obase = arith.muli %r, %c3136 : index
      scf.for %p = %zero to %c3136 step %one {
        %oh = arith.divui %p, %c56 : index
        %ow = arith.remui %p, %c56 : index
        %sum = scf.for %t = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c3136 : index
          %rowo = arith.muli %pc_h, %c56 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<752640xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<480xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1881600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<1881600xf32>, %partial: memref<13440xf32>, %partial2: memref<13440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 188160 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1881600xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1881600xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<13440xf32>
        memref.store %t2, %partial2[%out_index] : memref<13440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<1881600xf32>, %partial: memref<13440xf32>, %partial2: memref<13440xf32>, %save_mean: memref<60xf32>, %save_invstd: memref<60xf32>, %variance: memref<60xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<1881600xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<13440xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<13440xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<60xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<60xf32>
        memref.store %var, %variance[%slot_index] : memref<60xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_0(%running_mean: memref<60xf32>, %running_var: memref<60xf32>, %save_mean: memref<60xf32>, %variance: memref<60xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<60xf32>
      %mean = memref.load %save_mean[%i] : memref<60xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<60xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<60xf32>
      %old_var = memref.load %running_var[%i] : memref<60xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<60xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_0(%x: memref<1881600xf32>, %save_mean: memref<60xf32>, %save_invstd: memref<60xf32>, %weight: memref<60xf32>, %bias: memref<60xf32>, %y: memref<1881600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 60 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1881600xf32>
      %mean = memref.load %save_mean[%channel] : memref<60xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<60xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<60xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<60xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<1881600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_0(%input: memref<1881600xf32>, %weight: memref<540xf32>, %output: memref<1881600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c60 = arith.constant 60 : index
    %c1 = arith.constant 1 : index
    %c188160 = arith.constant 188160 : index
    %c3136 = arith.constant 3136 : index
    %c9 = arith.constant 9 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c60 : index
      %channel = arith.remui %r, %c60 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c188160 : index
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
          %xl = memref.load %input[%address] : memref<1881600xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<540xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1881600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_1(%x: memref<1881600xf32>, %save_mean: memref<60xf32>, %save_invstd: memref<60xf32>, %weight: memref<60xf32>, %bias: memref<60xf32>, %y: memref<1881600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 60 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1881600xf32>
      %mean = memref.load %save_mean[%channel] : memref<60xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<60xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<60xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<60xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<1881600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<1881600xf32>, %buf1: memref<1881600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c10 = arith.constant 10 : index
    %c20 = arith.constant 20 : index
    %c56 = arith.constant 56 : index
    %c3136 = arith.constant 3136 : index
    %c9408 = arith.constant 9408 : index
    %c62720 = arith.constant 62720 : index
    %c188160 = arith.constant 188160 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c56 : index
      %a0_t4 = arith.muli %a0_c4, %c1 : index
      %a0_q3 = arith.divui %i, %c56 : index
      %a0_c3 = arith.remui %a0_q3, %c56 : index
      %a0_t3 = arith.muli %a0_c3, %c56 : index
      %a0_q2 = arith.divui %i, %c3136 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c62720 : index
      %a0_q1 = arith.divui %i, %c9408 : index
      %a0_c1 = arith.remui %a0_q1, %c20 : index
      %a0_t1 = arith.muli %a0_c1, %c3136 : index
      %a0_q0 = arith.divui %i, %c188160 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c188160 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<1881600xf32>
      memref.store %x0, %buf1[%i] : memref<1881600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate(%input: memref<4800xf32>, %output: memref<48000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4800 = arith.constant 4800 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c4800 : index
      %v = memref.load %input[%src] : memref<4800xf32>
      memref.store %v, %output[%i] : memref<48000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<48000xf32>, %b: memref<1881600xf32>, %c: memref<7526400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 20 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 80 : index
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
          %av = memref.load %a[%a_index] : memref<48000xf32>
          %bv = memref.load %b[%b_index] : memref<1881600xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<7526400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<7526400xf32>, %partial: memref<53760xf32>, %partial2: memref<53760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 752640 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<7526400xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<7526400xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<53760xf32>
        memref.store %t2, %partial2[%out_index] : memref<53760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<7526400xf32>, %partial: memref<53760xf32>, %partial2: memref<53760xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %variance: memref<240xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<7526400xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<53760xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<53760xf32>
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

  func.func @bn_update_1(%running_mean: memref<240xf32>, %running_var: memref<240xf32>, %save_mean: memref<240xf32>, %variance: memref<240xf32>, %count: index) {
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

  func.func @bn_apply_2(%x: memref<7526400xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<7526400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 240 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<7526400xf32>
      %mean = memref.load %save_mean[%channel] : memref<240xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<240xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<240xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<240xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<7526400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_0(%input: memref<5760xf32>, %output: memref<57600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c5760 = arith.constant 5760 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c5760 : index
      %v = memref.load %input[%src] : memref<5760xf32>
      memref.store %v, %output[%i] : memref<57600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<57600xf32>, %b: memref<752640xf32>, %c: memref<7526400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 24 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 240 : index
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
          %av = memref.load %a[%a_index] : memref<57600xf32>
          %bv = memref.load %b[%b_index] : memref<752640xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<7526400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_3(%x: memref<7526400xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<7526400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 240 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<7526400xf32>
      %mean = memref.load %save_mean[%channel] : memref<240xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<240xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<240xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<240xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<7526400xf32>
      %tail0 = arith.addf %other0, %affine : f32
      memref.store %tail0, %y[%i] : memref<7526400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_1(%input: memref<7526400xf32>, %weight: memref<4800xf32>, %output: memref<1881600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c60 = arith.constant 60 : index
    %c20 = arith.constant 20 : index
    %c752640 = arith.constant 752640 : index
    %c250880 = arith.constant 250880 : index
    %c80 = arith.constant 80 : index
    %c3136 = arith.constant 3136 : index
    %c56 = arith.constant 56 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c60 : index
      %channel = arith.remui %r, %c60 : index
      %group = arith.divui %channel, %c20 : index
      %bbase = arith.muli %batch, %c752640 : index
      %gbase = arith.muli %group, %c250880 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c80 : index
      %obase = arith.muli %r, %c3136 : index
      scf.for %p = %zero to %c3136 step %one {
        %oh = arith.divui %p, %c56 : index
        %ow = arith.remui %p, %c56 : index
        %sum = scf.for %t = %zero to %c80 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c3136 : index
          %rowo = arith.muli %pc_h, %c56 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<7526400xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<4800xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1881600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_4(%x: memref<7526400xf32>, %save_mean: memref<240xf32>, %save_invstd: memref<240xf32>, %weight: memref<240xf32>, %bias: memref<240xf32>, %y: memref<7526400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 240 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<7526400xf32>
      %mean = memref.load %save_mean[%channel] : memref<240xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<240xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<240xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<240xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<7526400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<7526400xf32>, %buf1: memref<7526400xf32>, %buf2: memref<7526400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<7526400xf32>
      %x1 = memref.load %buf1[%i] : memref<7526400xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      %other0 = memref.load %buf1[%i] : memref<7526400xf32>
      %tail0 = arith.addf %r, %other0 : f32
      memref.store %tail0, %buf2[%i] : memref<7526400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_1(%input: memref<9600xf32>, %output: memref<96000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9600 = arith.constant 9600 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c9600 : index
      %v = memref.load %input[%src] : memref<9600xf32>
      memref.store %v, %output[%i] : memref<96000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_1(%a: memref<96000xf32>, %b: memref<7526400xf32>, %c: memref<3763200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 80 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 40 : index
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
          %av = memref.load %a[%a_index] : memref<96000xf32>
          %bv = memref.load %b[%b_index] : memref<7526400xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3763200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<3763200xf32>, %partial: memref<26880xf32>, %partial2: memref<26880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 376320 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<3763200xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<3763200xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<26880xf32>
        memref.store %t2, %partial2[%out_index] : memref<26880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<3763200xf32>, %partial: memref<26880xf32>, %partial2: memref<26880xf32>, %save_mean: memref<120xf32>, %save_invstd: memref<120xf32>, %variance: memref<120xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<3763200xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<26880xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<26880xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<120xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<120xf32>
        memref.store %var, %variance[%slot_index] : memref<120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_2(%running_mean: memref<120xf32>, %running_var: memref<120xf32>, %save_mean: memref<120xf32>, %variance: memref<120xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<120xf32>
      %mean = memref.load %save_mean[%i] : memref<120xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<120xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<120xf32>
      %old_var = memref.load %running_var[%i] : memref<120xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_5(%x: memref<3763200xf32>, %save_mean: memref<120xf32>, %save_invstd: memref<120xf32>, %weight: memref<120xf32>, %bias: memref<120xf32>, %y: memref<3763200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 120 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<3763200xf32>
      %mean = memref.load %save_mean[%channel] : memref<120xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<120xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<120xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<120xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<3763200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_2(%input: memref<3763200xf32>, %weight: memref<1080xf32>, %output: memref<3763200xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c120 = arith.constant 120 : index
    %c1 = arith.constant 1 : index
    %c376320 = arith.constant 376320 : index
    %c3136 = arith.constant 3136 : index
    %c9 = arith.constant 9 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c120 : index
      %channel = arith.remui %r, %c120 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c376320 : index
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
          %xl = memref.load %input[%address] : memref<3763200xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1080xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<3763200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_6(%x: memref<3763200xf32>, %save_mean: memref<120xf32>, %save_invstd: memref<120xf32>, %weight: memref<120xf32>, %bias: memref<120xf32>, %y: memref<3763200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 120 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<3763200xf32>
      %mean = memref.load %save_mean[%channel] : memref<120xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<120xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<120xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<120xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<3763200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<3763200xf32>, %buf1: memref<3763200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c10 = arith.constant 10 : index
    %c40 = arith.constant 40 : index
    %c56 = arith.constant 56 : index
    %c3136 = arith.constant 3136 : index
    %c9408 = arith.constant 9408 : index
    %c125440 = arith.constant 125440 : index
    %c376320 = arith.constant 376320 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c56 : index
      %a0_t4 = arith.muli %a0_c4, %c1 : index
      %a0_q3 = arith.divui %i, %c56 : index
      %a0_c3 = arith.remui %a0_q3, %c56 : index
      %a0_t3 = arith.muli %a0_c3, %c56 : index
      %a0_q2 = arith.divui %i, %c3136 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c125440 : index
      %a0_q1 = arith.divui %i, %c9408 : index
      %a0_c1 = arith.remui %a0_q1, %c40 : index
      %a0_t1 = arith.muli %a0_c1, %c3136 : index
      %a0_q0 = arith.divui %i, %c376320 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c376320 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<3763200xf32>
      memref.store %x0, %buf1[%i] : memref<3763200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_2(%input: memref<19200xf32>, %output: memref<192000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c19200 = arith.constant 19200 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c19200 : index
      %v = memref.load %input[%src] : memref<19200xf32>
      memref.store %v, %output[%i] : memref<192000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_2(%a: memref<192000xf32>, %b: memref<3763200xf32>, %c: memref<15052800xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 40 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 160 : index
    %sb = arith.constant 125440 : index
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
          %av = memref.load %a[%a_index] : memref<192000xf32>
          %bv = memref.load %b[%b_index] : memref<3763200xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<15052800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<15052800xf32>, %partial: memref<107520xf32>, %partial2: memref<107520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 1505280 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<15052800xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<15052800xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<107520xf32>
        memref.store %t2, %partial2[%out_index] : memref<107520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<15052800xf32>, %partial: memref<107520xf32>, %partial2: memref<107520xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %variance: memref<480xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<15052800xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<107520xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<107520xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_3(%running_mean: memref<480xf32>, %running_var: memref<480xf32>, %save_mean: memref<480xf32>, %variance: memref<480xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<480xf32>
      %mean = memref.load %save_mean[%i] : memref<480xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<480xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<480xf32>
      %old_var = memref.load %running_var[%i] : memref<480xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_7(%x: memref<15052800xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<15052800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 480 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<15052800xf32>
      %mean = memref.load %save_mean[%channel] : memref<480xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<480xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<480xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<480xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<15052800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_3(%a: memref<115200xf32>, %b: memref<752640xf32, strided<[1], offset: ?>>, %c: memref<1505280xf32, strided<[1], offset: ?>>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 240 : index
    %n = arith.constant 3136 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<115200xf32>
          %bv = memref.load %b[%b_index] : memref<752640xf32, strided<[1], offset: ?>>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1505280xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_8(%x: memref<15052800xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<15052800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 480 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<15052800xf32>
      %mean = memref.load %save_mean[%channel] : memref<480xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<480xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<480xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<480xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<15052800xf32>
      %tail0 = arith.addf %other0, %affine : f32
      memref.store %tail0, %y[%i] : memref<15052800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_4(%a: memref<192000xf32>, %b: memref<15052800xf32>, %c: memref<3763200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 160 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 40 : index
    %sb = arith.constant 501760 : index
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
          %av = memref.load %a[%a_index] : memref<192000xf32>
          %bv = memref.load %b[%b_index] : memref<15052800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3763200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_9(%x: memref<15052800xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<15052800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 480 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<15052800xf32>
      %mean = memref.load %save_mean[%channel] : memref<480xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<480xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<480xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<480xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<15052800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<15052800xf32>, %buf1: memref<15052800xf32>, %buf2: memref<15052800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<15052800xf32>
      %x1 = memref.load %buf1[%i] : memref<15052800xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      %other0 = memref.load %buf1[%i] : memref<15052800xf32>
      %tail0 = arith.addf %r, %other0 : f32
      memref.store %tail0, %buf2[%i] : memref<15052800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_3(%input: memref<38400xf32>, %output: memref<384000xf32>, %count: index) {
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

  func.func @conv_grouped_gemm_5(%a: memref<384000xf32>, %b: memref<15052800xf32>, %c: memref<7526400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 160 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 80 : index
    %sb = arith.constant 501760 : index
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
          %bv = memref.load %b[%b_index] : memref<15052800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<7526400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_3(%input: memref<7526400xf32>, %weight: memref<2160xf32>, %output: memref<7526400xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c240 = arith.constant 240 : index
    %c1 = arith.constant 1 : index
    %c752640 = arith.constant 752640 : index
    %c3136 = arith.constant 3136 : index
    %c9 = arith.constant 9 : index
    %c56 = arith.constant 56 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c240 : index
      %channel = arith.remui %r, %c240 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c752640 : index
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
          %xl = memref.load %input[%address] : memref<7526400xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<2160xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<7526400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<7526400xf32>, %buf1: memref<7526400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c10 = arith.constant 10 : index
    %c56 = arith.constant 56 : index
    %c80 = arith.constant 80 : index
    %c3136 = arith.constant 3136 : index
    %c9408 = arith.constant 9408 : index
    %c250880 = arith.constant 250880 : index
    %c752640 = arith.constant 752640 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c56 : index
      %a0_t4 = arith.muli %a0_c4, %c1 : index
      %a0_q3 = arith.divui %i, %c56 : index
      %a0_c3 = arith.remui %a0_q3, %c56 : index
      %a0_t3 = arith.muli %a0_c3, %c56 : index
      %a0_q2 = arith.divui %i, %c3136 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c250880 : index
      %a0_q1 = arith.divui %i, %c9408 : index
      %a0_c1 = arith.remui %a0_q1, %c80 : index
      %a0_t1 = arith.muli %a0_c1, %c3136 : index
      %a0_q0 = arith.divui %i, %c752640 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c752640 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<7526400xf32>
      memref.store %x0, %buf1[%i] : memref<7526400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_4(%input: memref<76800xf32>, %output: memref<768000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c76800 = arith.constant 76800 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c76800 : index
      %v = memref.load %input[%src] : memref<76800xf32>
      memref.store %v, %output[%i] : memref<768000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_6(%a: memref<768000xf32>, %b: memref<7526400xf32>, %c: memref<30105600xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 80 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 320 : index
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
          %av = memref.load %a[%a_index] : memref<768000xf32>
          %bv = memref.load %b[%b_index] : memref<7526400xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<30105600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<30105600xf32>, %partial: memref<122880xf32>, %partial2: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 3010560 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 128 : index
    %per_plane = arith.constant 12 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<30105600xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<30105600xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<122880xf32>
        memref.store %t2, %partial2[%out_index] : memref<122880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<30105600xf32>, %partial: memref<122880xf32>, %partial2: memref<122880xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %variance: memref<960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 128 : index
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
        %shift = memref.load %x[%plane] : memref<30105600xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<122880xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<122880xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_4(%running_mean: memref<960xf32>, %running_var: memref<960xf32>, %save_mean: memref<960xf32>, %variance: memref<960xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<960xf32>
      %mean = memref.load %save_mean[%i] : memref<960xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<960xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<960xf32>
      %old_var = memref.load %running_var[%i] : memref<960xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_10(%x: memref<30105600xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %weight: memref<960xf32>, %bias: memref<960xf32>, %y: memref<30105600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 960 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<30105600xf32>
      %mean = memref.load %save_mean[%channel] : memref<960xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<960xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<960xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<960xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<30105600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_5(%input: memref<460800xf32>, %output: memref<4608000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c460800 = arith.constant 460800 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c460800 : index
      %v = memref.load %input[%src] : memref<460800xf32>
      memref.store %v, %output[%i] : memref<4608000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_7(%a: memref<4608000xf32>, %b: memref<15052800xf32>, %c: memref<30105600xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 960 : index
    %sb = arith.constant 1505280 : index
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
          %av = memref.load %a[%a_index] : memref<4608000xf32>
          %bv = memref.load %b[%b_index] : memref<15052800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<30105600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_11(%x: memref<30105600xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %weight: memref<960xf32>, %bias: memref<960xf32>, %y: memref<30105600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 960 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<30105600xf32>
      %mean = memref.load %save_mean[%channel] : memref<960xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<960xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<960xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<960xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<30105600xf32>
      %tail0 = arith.addf %other0, %affine : f32
      memref.store %tail0, %y[%i] : memref<30105600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_8(%a: memref<768000xf32>, %b: memref<30105600xf32>, %c: memref<7526400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 320 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 80 : index
    %sb = arith.constant 1003520 : index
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
          %av = memref.load %a[%a_index] : memref<768000xf32>
          %bv = memref.load %b[%b_index] : memref<30105600xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<7526400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_12(%x: memref<30105600xf32>, %save_mean: memref<960xf32>, %save_invstd: memref<960xf32>, %weight: memref<960xf32>, %bias: memref<960xf32>, %y: memref<30105600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 960 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<30105600xf32>
      %mean = memref.load %save_mean[%channel] : memref<960xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<960xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<960xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<960xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<30105600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<30105600xf32>, %buf1: memref<30105600xf32>, %buf2: memref<30105600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<30105600xf32>
      %x1 = memref.load %buf1[%i] : memref<30105600xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      %other0 = memref.load %buf1[%i] : memref<30105600xf32>
      %tail0 = arith.addf %r, %other0 : f32
      memref.store %tail0, %buf2[%i] : memref<30105600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_6(%input: memref<983040xf32>, %output: memref<9830400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c983040 = arith.constant 983040 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c983040 : index
      %v = memref.load %input[%src] : memref<983040xf32>
      memref.store %v, %output[%i] : memref<9830400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_9(%a: memref<9830400xf32>, %b: memref<30105600xf32>, %c: memref<32112640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 960 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 3010560 : index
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
          %av = memref.load %a[%a_index] : memref<9830400xf32>
          %bv = memref.load %b[%b_index] : memref<30105600xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_5(%x: memref<32112640xf32>, %partial: memref<131072xf32>, %partial2: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 3211264 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 128 : index
    %per_plane = arith.constant 12 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<32112640xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<32112640xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<131072xf32>
        memref.store %t2, %partial2[%out_index] : memref<131072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_5(%x: memref<32112640xf32>, %partial: memref<131072xf32>, %partial2: memref<131072xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %variance: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 128 : index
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
        %shift = memref.load %x[%plane] : memref<32112640xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<131072xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<131072xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_5(%running_mean: memref<1024xf32>, %running_var: memref<1024xf32>, %save_mean: memref<1024xf32>, %variance: memref<1024xf32>, %count: index) {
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

  func.func @bn_apply_13(%x: memref<32112640xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 1024 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<32112640xf32>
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
      memref.store %tail0, %y[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<32112640xf32>, %output: memref<10240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 56 : index
    %width = arith.constant 56 : index
    %plane = arith.constant 3136 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1024 : index
    %outer_pitch = arith.constant 3211264 : index
    %lane_major = arith.constant 56 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x45440000 : f32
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
          %loaded = memref.load %input[%address] : memref<32112640xf32>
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
