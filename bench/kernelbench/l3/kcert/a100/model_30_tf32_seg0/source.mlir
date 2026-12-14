module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s250: memref<1505280xf32>, %ws_conv_col_1505280_s0: memref<1505280xf32>, %s0: memref<4608xf32>, %s1: memref<96xf32>, %s2: memref<96xf32>, %s3: memref<96xf32>, %s255: memref<3010560xf32>, %s7: memref<96xf32>, %s8: memref<96xf32>, %s257: memref<288xf32>, %s12: memref<27648xf32>, %s268: memref<1xf32>, %s6: memref<3xf32>, %s221: memref<338xf32>, %s9: memref<1024xf32>, %s10: memref<512xf32>, %s11: memref<1536xf32>, %s222: memref<2401xi64>, %s13: memref<9216xf32>, %s14: memref<96xf32>, %s4: memref<96xf32>, %s5: memref<96xf32>, %s289: memref<3010560xf32>, %s17: memref<36864xf32>, %s18: memref<384xf32>, %s291: memref<12042240xf32>, %s19: memref<36864xf32>, %s20: memref<96xf32>, %s15: memref<96xf32>, %s16: memref<96xf32>, %s298: memref<3010560xf32>, %s24: memref<96xf32>, %s25: memref<96xf32>, %s300: memref<288xf32>, %s29: memref<27648xf32>, %s311: memref<1xf32>, %s23: memref<3xf32>, %s224: memref<338xf32>, %s26: memref<1024xf32>, %s27: memref<512xf32>, %s28: memref<1536xf32>, %s225: memref<2401xi64>, %s223: memref<153664xf32>, %s30: memref<9216xf32>, %s31: memref<96xf32>, %s21: memref<96xf32>, %s22: memref<96xf32>, %s334: memref<3010560xf32>, %s34: memref<36864xf32>, %s35: memref<384xf32>, %s336: memref<12042240xf32>, %s36: memref<36864xf32>, %s37: memref<96xf32>, %s32: memref<96xf32>, %s33: memref<96xf32>, %s342: memref<3010560xf32>, %s38: memref<73728xf32>, %s39: memref<192xf32>, %s40: memref<192xf32>, %s347: memref<1505280xf32>, %s44: memref<192xf32>, %s45: memref<192xf32>, %s349: memref<576xf32>, %s49: memref<110592xf32>, %s360: memref<1xf32>, %s43: memref<6xf32>, %s226: memref<338xf32>, %s46: memref<1024xf32>, %s47: memref<512xf32>, %s48: memref<3072xf32>, %s227: memref<2401xi64>, %s375: memref<1505280xf32>, %s50: memref<36864xf32>, %s51: memref<192xf32>, %s41: memref<192xf32>, %s42: memref<192xf32>, %s381: memref<1505280xf32>, %s54: memref<147456xf32>, %s55: memref<768xf32>, %s383: memref<6021120xf32>, %s56: memref<147456xf32>, %s57: memref<192xf32>, %s52: memref<192xf32>, %s53: memref<192xf32>, %s390: memref<1505280xf32>, %s61: memref<192xf32>, %s62: memref<192xf32>, %s392: memref<576xf32>, %s66: memref<110592xf32>, %s403: memref<1xf32>, %s60: memref<6xf32>, %s229: memref<338xf32>, %s63: memref<1024xf32>, %s64: memref<512xf32>, %s65: memref<3072xf32>, %s230: memref<2401xi64>, %s228: memref<38416xf32>, %s419: memref<1505280xf32>, %s67: memref<36864xf32>, %s68: memref<192xf32>, %s58: memref<192xf32>, %s59: memref<192xf32>, %s426: memref<1505280xf32>, %s71: memref<147456xf32>, %s72: memref<768xf32>, %s428: memref<6021120xf32>, %s73: memref<147456xf32>, %s74: memref<192xf32>, %s69: memref<192xf32>, %s70: memref<192xf32>, %s434: memref<1505280xf32>, %s75: memref<294912xf32>, %s76: memref<384xf32>, %s77: memref<384xf32>, %s439: memref<752640xf32>, %s81: memref<384xf32>, %s82: memref<384xf32>, %s441: memref<1152xf32>, %s86: memref<442368xf32>, %s452: memref<1xf32>, %s80: memref<12xf32>, %s231: memref<338xf32>, %s83: memref<1024xf32>, %s84: memref<512xf32>, %s85: memref<6144xf32>, %s232: memref<2401xi64>, %s467: memref<752640xf32>, %s87: memref<147456xf32>, %s88: memref<384xf32>, %s78: memref<384xf32>, %s79: memref<384xf32>, %s473: memref<752640xf32>, %s91: memref<589824xf32>, %s92: memref<1536xf32>, %s475: memref<3010560xf32>, %s93: memref<589824xf32>, %s94: memref<384xf32>, %s89: memref<384xf32>, %s90: memref<384xf32>, %s482: memref<752640xf32>, %s98: memref<384xf32>, %s99: memref<384xf32>, %s484: memref<1152xf32>, %s103: memref<442368xf32>, %s495: memref<1xf32>, %s97: memref<12xf32>, %s234: memref<338xf32>, %s100: memref<1024xf32>, %s101: memref<512xf32>, %s102: memref<6144xf32>, %s235: memref<2401xi64>, %s233: memref<9604xf32>, %s511: memref<752640xf32>, %s104: memref<147456xf32>, %s105: memref<384xf32>, %s95: memref<384xf32>, %s96: memref<384xf32>, %s518: memref<752640xf32>, %s108: memref<589824xf32>, %s109: memref<1536xf32>, %s520: memref<3010560xf32>, %s110: memref<589824xf32>, %s111: memref<384xf32>, %s106: memref<384xf32>, %s107: memref<384xf32>, %s526: memref<752640xf32>, %s115: memref<384xf32>, %s116: memref<384xf32>, %s528: memref<1152xf32>, %s120: memref<442368xf32>, %s539: memref<1xf32>, %s114: memref<12xf32>, %s236: memref<338xf32>, %s117: memref<1024xf32>, %s118: memref<512xf32>, %s119: memref<6144xf32>, %s237: memref<2401xi64>, %s554: memref<752640xf32>, %s121: memref<147456xf32>, %s122: memref<384xf32>, %s112: memref<384xf32>, %s113: memref<384xf32>, %s560: memref<752640xf32>, %s125: memref<589824xf32>, %s126: memref<1536xf32>, %s562: memref<3010560xf32>, %s127: memref<589824xf32>, %s128: memref<384xf32>, %s123: memref<384xf32>, %s124: memref<384xf32>, %s569: memref<752640xf32>, %s132: memref<384xf32>, %s133: memref<384xf32>, %s571: memref<1152xf32>, %s137: memref<442368xf32>, %s582: memref<1xf32>, %s131: memref<12xf32>, %s239: memref<338xf32>, %s134: memref<1024xf32>, %s135: memref<512xf32>, %s136: memref<6144xf32>, %s240: memref<2401xi64>, %s238: memref<9604xf32>, %s598: memref<752640xf32>, %s138: memref<147456xf32>, %s139: memref<384xf32>, %s129: memref<384xf32>, %s130: memref<384xf32>, %s605: memref<752640xf32>, %s142: memref<589824xf32>, %s143: memref<1536xf32>, %s607: memref<3010560xf32>, %s144: memref<589824xf32>, %s145: memref<384xf32>, %s140: memref<384xf32>, %s141: memref<384xf32>, %s613: memref<752640xf32>, %s149: memref<384xf32>, %s150: memref<384xf32>, %s615: memref<1152xf32>, %s154: memref<442368xf32>, %s626: memref<1xf32>, %s148: memref<12xf32>, %s241: memref<338xf32>, %s151: memref<1024xf32>, %s152: memref<512xf32>, %s153: memref<6144xf32>, %s242: memref<2401xi64>, %s641: memref<752640xf32>, %s155: memref<147456xf32>, %s156: memref<384xf32>, %s146: memref<384xf32>, %s147: memref<384xf32>, %s647: memref<752640xf32>, %s159: memref<589824xf32>, %s160: memref<1536xf32>, %s649: memref<3010560xf32>, %s161: memref<589824xf32>, %s162: memref<384xf32>, %s157: memref<384xf32>, %s158: memref<384xf32>, %s656: memref<752640xf32>, %s166: memref<384xf32>, %s167: memref<384xf32>, %s658: memref<1152xf32>, %s171: memref<442368xf32>, %s669: memref<1xf32>, %s165: memref<12xf32>, %s244: memref<338xf32>, %s168: memref<1024xf32>, %s169: memref<512xf32>, %s170: memref<6144xf32>, %s245: memref<2401xi64>, %s243: memref<9604xf32>, %s685: memref<752640xf32>, %s172: memref<147456xf32>, %s173: memref<384xf32>, %s163: memref<384xf32>, %s164: memref<384xf32>, %s692: memref<752640xf32>, %s176: memref<589824xf32>, %s177: memref<1536xf32>, %s694: memref<3010560xf32>, %s178: memref<589824xf32>, %s179: memref<384xf32>, %s174: memref<384xf32>, %s175: memref<384xf32>, %s700: memref<752640xf32>, %s180: memref<1179648xf32>, %s181: memref<768xf32>, %s182: memref<768xf32>, %s702: memref<376320xf32>, %s186: memref<768xf32>, %s187: memref<768xf32>, %s706: memref<2304xf32>, %s191: memref<1769472xf32>, %s717: memref<1xf32>, %s185: memref<24xf32>, %s246: memref<338xf32>, %s188: memref<1024xf32>, %s189: memref<512xf32>, %s190: memref<12288xf32>, %s247: memref<2401xi64>, %s732: memref<376320xf32>, %s192: memref<589824xf32>, %s193: memref<768xf32>, %s183: memref<768xf32>, %s184: memref<768xf32>, %s737: memref<376320xf32>, %s196: memref<2359296xf32>, %s197: memref<3072xf32>, %s739: memref<1505280xf32>, %s198: memref<2359296xf32>, %s199: memref<768xf32>, %s194: memref<768xf32>, %s195: memref<768xf32>, %s744: memref<376320xf32>, %s203: memref<768xf32>, %s204: memref<768xf32>, %s746: memref<2304xf32>, %s208: memref<1769472xf32>, %s757: memref<1xf32>, %s202: memref<24xf32>, %s248: memref<338xf32>, %s205: memref<1024xf32>, %s206: memref<512xf32>, %s207: memref<12288xf32>, %s249: memref<2401xi64>, %s772: memref<376320xf32>, %s209: memref<589824xf32>, %s210: memref<768xf32>, %s200: memref<768xf32>, %s201: memref<768xf32>, %s777: memref<376320xf32>, %s213: memref<2359296xf32>, %s214: memref<3072xf32>, %s779: memref<1505280xf32>, %s215: memref<2359296xf32>, %s216: memref<768xf32>, %s211: memref<768xf32>, %s212: memref<768xf32>, %s217: memref<768xf32>, %s218: memref<768xf32>, %s219: memref<768000xf32>, %s220: memref<1000xf32>, %s789: memref<10000xf32>) {
    %c1505280 = arith.constant 1505280 : index
    %c31360 = arith.constant 31360 : index
    %c96 = arith.constant 96 : index
    %c48 = arith.constant 48 : index
    %c3010560 = arith.constant 3010560 : index
    %c288 = arith.constant 288 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c94080 = arith.constant 94080 : index
    %c49 = arith.constant 49 : index
    %c32 = arith.constant 32 : index
    %c3 = arith.constant 3 : index
    %c4609920 = arith.constant 4609920 : index
    %c169 = arith.constant 169 : index
    %c512 = arith.constant 512 : index
    %c2 = arith.constant 2 : index
    %c2401 = arith.constant 2401 : index
    %c7203 = arith.constant 7203 : index
    %c192 = arith.constant 192 : index
    %c384 = arith.constant 384 : index
    %c12042240 = arith.constant 12042240 : index
    %c62720 = arith.constant 62720 : index
    %c5376 = arith.constant 5376 : index
    %c5472 = arith.constant 5472 : index
    %c7840 = arith.constant 7840 : index
    %c576 = arith.constant 576 : index
    %c47040 = arith.constant 47040 : index
    %c6 = arith.constant 6 : index
    %c2304960 = arith.constant 2304960 : index
    %c14406 = arith.constant 14406 : index
    %c768 = arith.constant 768 : index
    %c6021120 = arith.constant 6021120 : index
    %c5568 = arith.constant 5568 : index
    %c1960 = arith.constant 1960 : index
    %c752640 = arith.constant 752640 : index
    %c1152 = arith.constant 1152 : index
    %c23520 = arith.constant 23520 : index
    %c12 = arith.constant 12 : index
    %c1152480 = arith.constant 1152480 : index
    %c28812 = arith.constant 28812 : index
    %c1536 = arith.constant 1536 : index
    %c5760 = arith.constant 5760 : index
    %c490 = arith.constant 490 : index
    %c2304 = arith.constant 2304 : index
    %c11760 = arith.constant 11760 : index
    %c376320 = arith.constant 376320 : index
    %c24 = arith.constant 24 : index
    %c576240 = arith.constant 576240 : index
    %c57624 = arith.constant 57624 : index
    %c3072 = arith.constant 3072 : index
    %c10 = arith.constant 10 : index
    %ws_conv_part_3010560_s0 = memref.alloc() : memref<3010560xf32>
    %s251 = memref.alloc() : memref<3010560xf32>
    %ws_layernorm_pack_3010560_s1 = memref.alloc() : memref<3010560xf32>
    %s253 = memref.alloc() : memref<31360xf32>
    %s254 = memref.alloc() : memref<31360xf32>
    %ws_layernorm_pack_3010560_s2 = memref.alloc() : memref<3010560xf32>
    %s252 = memref.alloc() : memref<3010560xf32>
    %s256 = memref.alloc() : memref<96xf32>
    %s258 = memref.alloc() : memref<9031680xf32>
    %s259 = memref.alloc() : memref<94080xf32>
    %s260 = memref.alloc() : memref<94080xf32>
    %s261 = memref.alloc() : memref<3010560xf32>
    %s262 = memref.alloc() : memref<94080xf32>
    %s263 = memref.alloc() : memref<94080xf32>
    %s264 = memref.alloc() : memref<3010560xf32>
    %s265 = memref.alloc() : memref<3010560xf32>
    %s266 = memref.alloc() : memref<3010560xf32>
    %s267 = memref.alloc() : memref<4609920xf32>
    %s269 = memref.alloc() : memref<1xf32>
    %s270 = memref.alloc() : memref<3xf32>
    %s271 = memref.alloc() : memref<3xf32>
    %s272 = memref.alloc() : memref<4609920xf32>
    %s273 = memref.alloc() : memref<86528xf32>
    %s274 = memref.alloc() : memref<507xf32>
    %s275 = memref.alloc() : memref<7203xf32>
    %s277 = memref.alloc() : memref<7203xf32>
    %s278 = memref.alloc() : memref<7203xf32>
    %s279 = memref.alloc() : memref<4609920xf32>
    %ws_softmax_658560_pm_s28 = memref.alloc() : memref<658560xf32>
    %ws_softmax_658560_ps_s28 = memref.alloc() : memref<658560xf32>
    %softmax_62_maximum = memref.alloc() : memref<94080xf32>
    %softmax_62_total = memref.alloc() : memref<94080xf32>
    %s280 = memref.alloc() : memref<4609920xf32>
    %s281 = memref.alloc() : memref<3010560xf32>
    %s282 = memref.alloc() : memref<3010560xf32>
    %s283 = memref.alloc() : memref<3010560xf32>
    %s284 = memref.alloc() : memref<3010560xf32>
    %s285 = memref.alloc() : memref<3010560xf32>
    %s286 = memref.alloc() : memref<3010560xf32>
    %s290 = memref.alloc() : memref<12042240xf32>
    %ws_s292_6021120_s40 = memref.alloc() : memref<6021120xf32>
    %s292 = memref.alloc() : memref<3010560xf32>
    %s293 = memref.alloc() : memref<3010560xf32>
    %s296 = memref.alloc() : memref<3010560xf32>
    %s297 = memref.alloc() : memref<3010560xf32>
    %s299 = memref.alloc() : memref<96xf32>
    %s301 = memref.alloc() : memref<9031680xf32>
    %s302 = memref.alloc() : memref<94080xf32>
    %s303 = memref.alloc() : memref<94080xf32>
    %s304 = memref.alloc() : memref<3010560xf32>
    %s305 = memref.alloc() : memref<94080xf32>
    %s306 = memref.alloc() : memref<94080xf32>
    %s307 = memref.alloc() : memref<3010560xf32>
    %s308 = memref.alloc() : memref<3010560xf32>
    %s309 = memref.alloc() : memref<3010560xf32>
    %s310 = memref.alloc() : memref<4609920xf32>
    %s312 = memref.alloc() : memref<1xf32>
    %s313 = memref.alloc() : memref<3xf32>
    %s314 = memref.alloc() : memref<3xf32>
    %s315 = memref.alloc() : memref<4609920xf32>
    %s316 = memref.alloc() : memref<86528xf32>
    %s317 = memref.alloc() : memref<507xf32>
    %s318 = memref.alloc() : memref<7203xf32>
    %s320 = memref.alloc() : memref<7203xf32>
    %s321 = memref.alloc() : memref<7203xf32>
    %s322 = memref.alloc() : memref<4609920xf32>
    %s323 = memref.alloc() : memref<4609920xf32>
    %ws_softmax_658560_pm_s71 = memref.alloc() : memref<658560xf32>
    %ws_softmax_658560_ps_s71 = memref.alloc() : memref<658560xf32>
    %softmax_160_maximum = memref.alloc() : memref<94080xf32>
    %softmax_160_total = memref.alloc() : memref<94080xf32>
    %s324 = memref.alloc() : memref<4609920xf32>
    %s325 = memref.alloc() : memref<3010560xf32>
    %s326 = memref.alloc() : memref<3010560xf32>
    %s327 = memref.alloc() : memref<3010560xf32>
    %s328 = memref.alloc() : memref<3010560xf32>
    %s329 = memref.alloc() : memref<3010560xf32>
    %s330 = memref.alloc() : memref<3010560xf32>
    %s331 = memref.alloc() : memref<3010560xf32>
    %s335 = memref.alloc() : memref<12042240xf32>
    %ws_s337_6021120_s84 = memref.alloc() : memref<6021120xf32>
    %s337 = memref.alloc() : memref<3010560xf32>
    %s338 = memref.alloc() : memref<3010560xf32>
    %s341 = memref.alloc() : memref<3010560xf32>
    %s343 = memref.alloc() : memref<1505280xf32>
    %s344 = memref.alloc() : memref<1505280xf32>
    %s348 = memref.alloc() : memref<192xf32>
    %s350 = memref.alloc() : memref<4515840xf32>
    %s351 = memref.alloc() : memref<47040xf32>
    %s352 = memref.alloc() : memref<47040xf32>
    %s353 = memref.alloc() : memref<1505280xf32>
    %s354 = memref.alloc() : memref<47040xf32>
    %s355 = memref.alloc() : memref<47040xf32>
    %s356 = memref.alloc() : memref<1505280xf32>
    %s357 = memref.alloc() : memref<1505280xf32>
    %s358 = memref.alloc() : memref<1505280xf32>
    %s359 = memref.alloc() : memref<2304960xf32>
    %s361 = memref.alloc() : memref<1xf32>
    %s362 = memref.alloc() : memref<6xf32>
    %s363 = memref.alloc() : memref<6xf32>
    %s364 = memref.alloc() : memref<2304960xf32>
    %s365 = memref.alloc() : memref<86528xf32>
    %s366 = memref.alloc() : memref<1014xf32>
    %s367 = memref.alloc() : memref<14406xf32>
    %s369 = memref.alloc() : memref<14406xf32>
    %s370 = memref.alloc() : memref<14406xf32>
    %s371 = memref.alloc() : memref<2304960xf32>
    %ws_softmax_329280_pm_s117 = memref.alloc() : memref<329280xf32>
    %ws_softmax_329280_ps_s117 = memref.alloc() : memref<329280xf32>
    %softmax_269_maximum = memref.alloc() : memref<47040xf32>
    %softmax_269_total = memref.alloc() : memref<47040xf32>
    %s372 = memref.alloc() : memref<2304960xf32>
    %s373 = memref.alloc() : memref<1505280xf32>
    %s374 = memref.alloc() : memref<1505280xf32>
    %s376 = memref.alloc() : memref<1505280xf32>
    %s377 = memref.alloc() : memref<1505280xf32>
    %s378 = memref.alloc() : memref<1505280xf32>
    %s382 = memref.alloc() : memref<6021120xf32>
    %s384 = memref.alloc() : memref<1505280xf32>
    %s385 = memref.alloc() : memref<1505280xf32>
    %s388 = memref.alloc() : memref<1505280xf32>
    %s389 = memref.alloc() : memref<1505280xf32>
    %s391 = memref.alloc() : memref<192xf32>
    %s393 = memref.alloc() : memref<4515840xf32>
    %s394 = memref.alloc() : memref<47040xf32>
    %s395 = memref.alloc() : memref<47040xf32>
    %s396 = memref.alloc() : memref<1505280xf32>
    %s397 = memref.alloc() : memref<47040xf32>
    %s398 = memref.alloc() : memref<47040xf32>
    %s399 = memref.alloc() : memref<1505280xf32>
    %s400 = memref.alloc() : memref<1505280xf32>
    %s401 = memref.alloc() : memref<1505280xf32>
    %s402 = memref.alloc() : memref<2304960xf32>
    %s404 = memref.alloc() : memref<1xf32>
    %s405 = memref.alloc() : memref<6xf32>
    %s406 = memref.alloc() : memref<6xf32>
    %s407 = memref.alloc() : memref<2304960xf32>
    %s408 = memref.alloc() : memref<86528xf32>
    %s409 = memref.alloc() : memref<1014xf32>
    %s410 = memref.alloc() : memref<14406xf32>
    %s412 = memref.alloc() : memref<14406xf32>
    %s413 = memref.alloc() : memref<14406xf32>
    %s414 = memref.alloc() : memref<2304960xf32>
    %s415 = memref.alloc() : memref<2304960xf32>
    %ws_softmax_329280_pm_s160 = memref.alloc() : memref<329280xf32>
    %ws_softmax_329280_ps_s160 = memref.alloc() : memref<329280xf32>
    %softmax_367_maximum = memref.alloc() : memref<47040xf32>
    %softmax_367_total = memref.alloc() : memref<47040xf32>
    %s416 = memref.alloc() : memref<2304960xf32>
    %s417 = memref.alloc() : memref<1505280xf32>
    %s418 = memref.alloc() : memref<1505280xf32>
    %s420 = memref.alloc() : memref<1505280xf32>
    %s421 = memref.alloc() : memref<1505280xf32>
    %s422 = memref.alloc() : memref<1505280xf32>
    %s423 = memref.alloc() : memref<1505280xf32>
    %s427 = memref.alloc() : memref<6021120xf32>
    %s429 = memref.alloc() : memref<1505280xf32>
    %s430 = memref.alloc() : memref<1505280xf32>
    %s433 = memref.alloc() : memref<1505280xf32>
    %s435 = memref.alloc() : memref<752640xf32>
    %s436 = memref.alloc() : memref<752640xf32>
    %s440 = memref.alloc() : memref<384xf32>
    %s442 = memref.alloc() : memref<2257920xf32>
    %s443 = memref.alloc() : memref<23520xf32>
    %s444 = memref.alloc() : memref<23520xf32>
    %s445 = memref.alloc() : memref<752640xf32>
    %s446 = memref.alloc() : memref<23520xf32>
    %s447 = memref.alloc() : memref<23520xf32>
    %s448 = memref.alloc() : memref<752640xf32>
    %s449 = memref.alloc() : memref<752640xf32>
    %s450 = memref.alloc() : memref<752640xf32>
    %s451 = memref.alloc() : memref<1152480xf32>
    %s453 = memref.alloc() : memref<1xf32>
    %s454 = memref.alloc() : memref<12xf32>
    %s455 = memref.alloc() : memref<12xf32>
    %s456 = memref.alloc() : memref<1152480xf32>
    %s457 = memref.alloc() : memref<86528xf32>
    %s458 = memref.alloc() : memref<2028xf32>
    %s459 = memref.alloc() : memref<28812xf32>
    %s461 = memref.alloc() : memref<28812xf32>
    %s462 = memref.alloc() : memref<28812xf32>
    %s463 = memref.alloc() : memref<1152480xf32>
    %softmax_476_maximum = memref.alloc() : memref<23520xf32>
    %softmax_476_total = memref.alloc() : memref<23520xf32>
    %s464 = memref.alloc() : memref<1152480xf32>
    %s465 = memref.alloc() : memref<752640xf32>
    %s466 = memref.alloc() : memref<752640xf32>
    %s468 = memref.alloc() : memref<752640xf32>
    %s469 = memref.alloc() : memref<752640xf32>
    %s470 = memref.alloc() : memref<752640xf32>
    %s474 = memref.alloc() : memref<3010560xf32>
    %s476 = memref.alloc() : memref<752640xf32>
    %s477 = memref.alloc() : memref<752640xf32>
    %s480 = memref.alloc() : memref<752640xf32>
    %s481 = memref.alloc() : memref<752640xf32>
    %s483 = memref.alloc() : memref<384xf32>
    %s485 = memref.alloc() : memref<2257920xf32>
    %s486 = memref.alloc() : memref<23520xf32>
    %s487 = memref.alloc() : memref<23520xf32>
    %s488 = memref.alloc() : memref<752640xf32>
    %s489 = memref.alloc() : memref<23520xf32>
    %s490 = memref.alloc() : memref<23520xf32>
    %s491 = memref.alloc() : memref<752640xf32>
    %s492 = memref.alloc() : memref<752640xf32>
    %s493 = memref.alloc() : memref<752640xf32>
    %s494 = memref.alloc() : memref<1152480xf32>
    %s496 = memref.alloc() : memref<1xf32>
    %s497 = memref.alloc() : memref<12xf32>
    %s498 = memref.alloc() : memref<12xf32>
    %s499 = memref.alloc() : memref<1152480xf32>
    %s500 = memref.alloc() : memref<86528xf32>
    %s501 = memref.alloc() : memref<2028xf32>
    %s502 = memref.alloc() : memref<28812xf32>
    %s504 = memref.alloc() : memref<28812xf32>
    %s505 = memref.alloc() : memref<28812xf32>
    %s506 = memref.alloc() : memref<1152480xf32>
    %s507 = memref.alloc() : memref<1152480xf32>
    %softmax_574_maximum = memref.alloc() : memref<23520xf32>
    %softmax_574_total = memref.alloc() : memref<23520xf32>
    %s508 = memref.alloc() : memref<1152480xf32>
    %s509 = memref.alloc() : memref<752640xf32>
    %s510 = memref.alloc() : memref<752640xf32>
    %s512 = memref.alloc() : memref<752640xf32>
    %s513 = memref.alloc() : memref<752640xf32>
    %s514 = memref.alloc() : memref<752640xf32>
    %s515 = memref.alloc() : memref<752640xf32>
    %s519 = memref.alloc() : memref<3010560xf32>
    %s521 = memref.alloc() : memref<752640xf32>
    %s522 = memref.alloc() : memref<752640xf32>
    %s525 = memref.alloc() : memref<752640xf32>
    %s527 = memref.alloc() : memref<384xf32>
    %s529 = memref.alloc() : memref<2257920xf32>
    %s530 = memref.alloc() : memref<23520xf32>
    %s531 = memref.alloc() : memref<23520xf32>
    %s532 = memref.alloc() : memref<752640xf32>
    %s533 = memref.alloc() : memref<23520xf32>
    %s534 = memref.alloc() : memref<23520xf32>
    %s535 = memref.alloc() : memref<752640xf32>
    %s536 = memref.alloc() : memref<752640xf32>
    %s537 = memref.alloc() : memref<752640xf32>
    %s538 = memref.alloc() : memref<1152480xf32>
    %s540 = memref.alloc() : memref<1xf32>
    %s541 = memref.alloc() : memref<12xf32>
    %s542 = memref.alloc() : memref<12xf32>
    %s543 = memref.alloc() : memref<1152480xf32>
    %s544 = memref.alloc() : memref<86528xf32>
    %s545 = memref.alloc() : memref<2028xf32>
    %s546 = memref.alloc() : memref<28812xf32>
    %s548 = memref.alloc() : memref<28812xf32>
    %s549 = memref.alloc() : memref<28812xf32>
    %s550 = memref.alloc() : memref<1152480xf32>
    %softmax_667_maximum = memref.alloc() : memref<23520xf32>
    %softmax_667_total = memref.alloc() : memref<23520xf32>
    %s551 = memref.alloc() : memref<1152480xf32>
    %s552 = memref.alloc() : memref<752640xf32>
    %s553 = memref.alloc() : memref<752640xf32>
    %s555 = memref.alloc() : memref<752640xf32>
    %s556 = memref.alloc() : memref<752640xf32>
    %s557 = memref.alloc() : memref<752640xf32>
    %s561 = memref.alloc() : memref<3010560xf32>
    %s563 = memref.alloc() : memref<752640xf32>
    %s564 = memref.alloc() : memref<752640xf32>
    %s567 = memref.alloc() : memref<752640xf32>
    %s568 = memref.alloc() : memref<752640xf32>
    %s570 = memref.alloc() : memref<384xf32>
    %s572 = memref.alloc() : memref<2257920xf32>
    %s573 = memref.alloc() : memref<23520xf32>
    %s574 = memref.alloc() : memref<23520xf32>
    %s575 = memref.alloc() : memref<752640xf32>
    %s576 = memref.alloc() : memref<23520xf32>
    %s577 = memref.alloc() : memref<23520xf32>
    %s578 = memref.alloc() : memref<752640xf32>
    %s579 = memref.alloc() : memref<752640xf32>
    %s580 = memref.alloc() : memref<752640xf32>
    %s581 = memref.alloc() : memref<1152480xf32>
    %s583 = memref.alloc() : memref<1xf32>
    %s584 = memref.alloc() : memref<12xf32>
    %s585 = memref.alloc() : memref<12xf32>
    %s586 = memref.alloc() : memref<1152480xf32>
    %s587 = memref.alloc() : memref<86528xf32>
    %s588 = memref.alloc() : memref<2028xf32>
    %s589 = memref.alloc() : memref<28812xf32>
    %s591 = memref.alloc() : memref<28812xf32>
    %s592 = memref.alloc() : memref<28812xf32>
    %s593 = memref.alloc() : memref<1152480xf32>
    %s594 = memref.alloc() : memref<1152480xf32>
    %softmax_765_maximum = memref.alloc() : memref<23520xf32>
    %softmax_765_total = memref.alloc() : memref<23520xf32>
    %s595 = memref.alloc() : memref<1152480xf32>
    %s596 = memref.alloc() : memref<752640xf32>
    %s597 = memref.alloc() : memref<752640xf32>
    %s599 = memref.alloc() : memref<752640xf32>
    %s600 = memref.alloc() : memref<752640xf32>
    %s601 = memref.alloc() : memref<752640xf32>
    %s602 = memref.alloc() : memref<752640xf32>
    %s606 = memref.alloc() : memref<3010560xf32>
    %s608 = memref.alloc() : memref<752640xf32>
    %s609 = memref.alloc() : memref<752640xf32>
    %s612 = memref.alloc() : memref<752640xf32>
    %s614 = memref.alloc() : memref<384xf32>
    %s616 = memref.alloc() : memref<2257920xf32>
    %s617 = memref.alloc() : memref<23520xf32>
    %s618 = memref.alloc() : memref<23520xf32>
    %s619 = memref.alloc() : memref<752640xf32>
    %s620 = memref.alloc() : memref<23520xf32>
    %s621 = memref.alloc() : memref<23520xf32>
    %s622 = memref.alloc() : memref<752640xf32>
    %s623 = memref.alloc() : memref<752640xf32>
    %s624 = memref.alloc() : memref<752640xf32>
    %s625 = memref.alloc() : memref<1152480xf32>
    %s627 = memref.alloc() : memref<1xf32>
    %s628 = memref.alloc() : memref<12xf32>
    %s629 = memref.alloc() : memref<12xf32>
    %s630 = memref.alloc() : memref<1152480xf32>
    %s631 = memref.alloc() : memref<86528xf32>
    %s632 = memref.alloc() : memref<2028xf32>
    %s633 = memref.alloc() : memref<28812xf32>
    %s635 = memref.alloc() : memref<28812xf32>
    %s636 = memref.alloc() : memref<28812xf32>
    %s637 = memref.alloc() : memref<1152480xf32>
    %softmax_858_maximum = memref.alloc() : memref<23520xf32>
    %softmax_858_total = memref.alloc() : memref<23520xf32>
    %s638 = memref.alloc() : memref<1152480xf32>
    %s639 = memref.alloc() : memref<752640xf32>
    %s640 = memref.alloc() : memref<752640xf32>
    %s642 = memref.alloc() : memref<752640xf32>
    %s643 = memref.alloc() : memref<752640xf32>
    %s644 = memref.alloc() : memref<752640xf32>
    %s648 = memref.alloc() : memref<3010560xf32>
    %s650 = memref.alloc() : memref<752640xf32>
    %s651 = memref.alloc() : memref<752640xf32>
    %s654 = memref.alloc() : memref<752640xf32>
    %s655 = memref.alloc() : memref<752640xf32>
    %s657 = memref.alloc() : memref<384xf32>
    %s659 = memref.alloc() : memref<2257920xf32>
    %s660 = memref.alloc() : memref<23520xf32>
    %s661 = memref.alloc() : memref<23520xf32>
    %s662 = memref.alloc() : memref<752640xf32>
    %s663 = memref.alloc() : memref<23520xf32>
    %s664 = memref.alloc() : memref<23520xf32>
    %s665 = memref.alloc() : memref<752640xf32>
    %s666 = memref.alloc() : memref<752640xf32>
    %s667 = memref.alloc() : memref<752640xf32>
    %s668 = memref.alloc() : memref<1152480xf32>
    %s670 = memref.alloc() : memref<1xf32>
    %s671 = memref.alloc() : memref<12xf32>
    %s672 = memref.alloc() : memref<12xf32>
    %s673 = memref.alloc() : memref<1152480xf32>
    %s674 = memref.alloc() : memref<86528xf32>
    %s675 = memref.alloc() : memref<2028xf32>
    %s676 = memref.alloc() : memref<28812xf32>
    %s678 = memref.alloc() : memref<28812xf32>
    %s679 = memref.alloc() : memref<28812xf32>
    %s680 = memref.alloc() : memref<1152480xf32>
    %s681 = memref.alloc() : memref<1152480xf32>
    %softmax_956_maximum = memref.alloc() : memref<23520xf32>
    %softmax_956_total = memref.alloc() : memref<23520xf32>
    %s682 = memref.alloc() : memref<1152480xf32>
    %s683 = memref.alloc() : memref<752640xf32>
    %s684 = memref.alloc() : memref<752640xf32>
    %s686 = memref.alloc() : memref<752640xf32>
    %s687 = memref.alloc() : memref<752640xf32>
    %s688 = memref.alloc() : memref<752640xf32>
    %s689 = memref.alloc() : memref<752640xf32>
    %s693 = memref.alloc() : memref<3010560xf32>
    %s695 = memref.alloc() : memref<752640xf32>
    %s696 = memref.alloc() : memref<752640xf32>
    %s699 = memref.alloc() : memref<752640xf32>
    %s701 = memref.alloc() : memref<376320xf32>
    %s705 = memref.alloc() : memref<768xf32>
    %s707 = memref.alloc() : memref<1128960xf32>
    %s708 = memref.alloc() : memref<11760xf32>
    %s709 = memref.alloc() : memref<11760xf32>
    %s710 = memref.alloc() : memref<376320xf32>
    %s711 = memref.alloc() : memref<11760xf32>
    %s712 = memref.alloc() : memref<11760xf32>
    %s713 = memref.alloc() : memref<376320xf32>
    %s714 = memref.alloc() : memref<376320xf32>
    %s715 = memref.alloc() : memref<376320xf32>
    %s716 = memref.alloc() : memref<576240xf32>
    %s718 = memref.alloc() : memref<1xf32>
    %s719 = memref.alloc() : memref<24xf32>
    %s720 = memref.alloc() : memref<24xf32>
    %s721 = memref.alloc() : memref<576240xf32>
    %s722 = memref.alloc() : memref<86528xf32>
    %s723 = memref.alloc() : memref<4056xf32>
    %s724 = memref.alloc() : memref<57624xf32>
    %s726 = memref.alloc() : memref<57624xf32>
    %s727 = memref.alloc() : memref<57624xf32>
    %s728 = memref.alloc() : memref<576240xf32>
    %s729 = memref.alloc() : memref<576240xf32>
    %s730 = memref.alloc() : memref<376320xf32>
    %s731 = memref.alloc() : memref<376320xf32>
    %s733 = memref.alloc() : memref<376320xf32>
    %s734 = memref.alloc() : memref<376320xf32>
    %s738 = memref.alloc() : memref<1505280xf32>
    %s740 = memref.alloc() : memref<376320xf32>
    %s741 = memref.alloc() : memref<376320xf32>
    %s745 = memref.alloc() : memref<768xf32>
    %s747 = memref.alloc() : memref<1128960xf32>
    %s748 = memref.alloc() : memref<11760xf32>
    %s749 = memref.alloc() : memref<11760xf32>
    %s750 = memref.alloc() : memref<376320xf32>
    %s751 = memref.alloc() : memref<11760xf32>
    %s752 = memref.alloc() : memref<11760xf32>
    %s753 = memref.alloc() : memref<376320xf32>
    %s754 = memref.alloc() : memref<376320xf32>
    %s755 = memref.alloc() : memref<376320xf32>
    %s756 = memref.alloc() : memref<576240xf32>
    %s758 = memref.alloc() : memref<1xf32>
    %s759 = memref.alloc() : memref<24xf32>
    %s760 = memref.alloc() : memref<24xf32>
    %s761 = memref.alloc() : memref<576240xf32>
    %s762 = memref.alloc() : memref<86528xf32>
    %s763 = memref.alloc() : memref<4056xf32>
    %s764 = memref.alloc() : memref<57624xf32>
    %s766 = memref.alloc() : memref<57624xf32>
    %s767 = memref.alloc() : memref<57624xf32>
    %s768 = memref.alloc() : memref<576240xf32>
    %s769 = memref.alloc() : memref<576240xf32>
    %s770 = memref.alloc() : memref<376320xf32>
    %s771 = memref.alloc() : memref<376320xf32>
    %s773 = memref.alloc() : memref<376320xf32>
    %s774 = memref.alloc() : memref<376320xf32>
    %s778 = memref.alloc() : memref<1505280xf32>
    %s780 = memref.alloc() : memref<376320xf32>
    %s781 = memref.alloc() : memref<376320xf32>
    %s784 = memref.alloc() : memref<376320xf32>
    %s785 = memref.alloc() : memref<376320xf32>
    %s788 = memref.alloc() : memref<7680xf32>
    %sv_s258_0 = memref.subview %s258[%c0][9031488][1] : memref<9031680xf32> to memref<9031488xf32, strided<[1], offset: ?>>
    %sv_s258_96 = memref.subview %s258[%c96][9031488][1] : memref<9031680xf32> to memref<9031488xf32, strided<[1], offset: ?>>
    %sv_s258_192 = memref.subview %s258[%c192][9031488][1] : memref<9031680xf32> to memref<9031488xf32, strided<[1], offset: ?>>
    %sv_s301_0 = memref.subview %s301[%c0][9031488][1] : memref<9031680xf32> to memref<9031488xf32, strided<[1], offset: ?>>
    %sv_s301_96 = memref.subview %s301[%c96][9031488][1] : memref<9031680xf32> to memref<9031488xf32, strided<[1], offset: ?>>
    %sv_s301_192 = memref.subview %s301[%c192][9031488][1] : memref<9031680xf32> to memref<9031488xf32, strided<[1], offset: ?>>
    %sv_s341_0 = memref.subview %s341[%c0][3005088][1] : memref<3010560xf32> to memref<3005088xf32, strided<[1], offset: ?>>
    %sv_s341_5376 = memref.subview %s341[%c5376][3005088][1] : memref<3010560xf32> to memref<3005088xf32, strided<[1], offset: ?>>
    %sv_s341_96 = memref.subview %s341[%c96][3005088][1] : memref<3010560xf32> to memref<3005088xf32, strided<[1], offset: ?>>
    %sv_s341_5472 = memref.subview %s341[%c5472][3005088][1] : memref<3010560xf32> to memref<3005088xf32, strided<[1], offset: ?>>
    %sv_s350_0 = memref.subview %s350[%c0][4515456][1] : memref<4515840xf32> to memref<4515456xf32, strided<[1], offset: ?>>
    %sv_s350_192 = memref.subview %s350[%c192][4515456][1] : memref<4515840xf32> to memref<4515456xf32, strided<[1], offset: ?>>
    %sv_s350_384 = memref.subview %s350[%c384][4515456][1] : memref<4515840xf32> to memref<4515456xf32, strided<[1], offset: ?>>
    %sv_s393_0 = memref.subview %s393[%c0][4515456][1] : memref<4515840xf32> to memref<4515456xf32, strided<[1], offset: ?>>
    %sv_s393_192 = memref.subview %s393[%c192][4515456][1] : memref<4515840xf32> to memref<4515456xf32, strided<[1], offset: ?>>
    %sv_s393_384 = memref.subview %s393[%c384][4515456][1] : memref<4515840xf32> to memref<4515456xf32, strided<[1], offset: ?>>
    %sv_s433_0 = memref.subview %s433[%c0][1499712][1] : memref<1505280xf32> to memref<1499712xf32, strided<[1], offset: ?>>
    %sv_s433_5376 = memref.subview %s433[%c5376][1499712][1] : memref<1505280xf32> to memref<1499712xf32, strided<[1], offset: ?>>
    %sv_s433_192 = memref.subview %s433[%c192][1499712][1] : memref<1505280xf32> to memref<1499712xf32, strided<[1], offset: ?>>
    %sv_s433_5568 = memref.subview %s433[%c5568][1499712][1] : memref<1505280xf32> to memref<1499712xf32, strided<[1], offset: ?>>
    %sv_s442_0 = memref.subview %s442[%c0][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s442_384 = memref.subview %s442[%c384][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s442_768 = memref.subview %s442[%c768][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s485_0 = memref.subview %s485[%c0][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s485_384 = memref.subview %s485[%c384][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s485_768 = memref.subview %s485[%c768][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s529_0 = memref.subview %s529[%c0][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s529_384 = memref.subview %s529[%c384][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s529_768 = memref.subview %s529[%c768][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s572_0 = memref.subview %s572[%c0][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s572_384 = memref.subview %s572[%c384][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s572_768 = memref.subview %s572[%c768][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s616_0 = memref.subview %s616[%c0][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s616_384 = memref.subview %s616[%c384][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s616_768 = memref.subview %s616[%c768][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s659_0 = memref.subview %s659[%c0][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s659_384 = memref.subview %s659[%c384][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s659_768 = memref.subview %s659[%c768][2257152][1] : memref<2257920xf32> to memref<2257152xf32, strided<[1], offset: ?>>
    %sv_s699_0 = memref.subview %s699[%c0][746880][1] : memref<752640xf32> to memref<746880xf32, strided<[1], offset: ?>>
    %sv_s699_5376 = memref.subview %s699[%c5376][746880][1] : memref<752640xf32> to memref<746880xf32, strided<[1], offset: ?>>
    %sv_s699_384 = memref.subview %s699[%c384][746880][1] : memref<752640xf32> to memref<746880xf32, strided<[1], offset: ?>>
    %sv_s699_5760 = memref.subview %s699[%c5760][746880][1] : memref<752640xf32> to memref<746880xf32, strided<[1], offset: ?>>
    %sv_s707_0 = memref.subview %s707[%c0][1127424][1] : memref<1128960xf32> to memref<1127424xf32, strided<[1], offset: ?>>
    %sv_s707_768 = memref.subview %s707[%c768][1127424][1] : memref<1128960xf32> to memref<1127424xf32, strided<[1], offset: ?>>
    %sv_s707_1536 = memref.subview %s707[%c1536][1127424][1] : memref<1128960xf32> to memref<1127424xf32, strided<[1], offset: ?>>
    %sv_s747_0 = memref.subview %s747[%c0][1127424][1] : memref<1128960xf32> to memref<1127424xf32, strided<[1], offset: ?>>
    %sv_s747_768 = memref.subview %s747[%c768][1127424][1] : memref<1128960xf32> to memref<1127424xf32, strided<[1], offset: ?>>
    %sv_s747_1536 = memref.subview %s747[%c1536][1127424][1] : memref<1128960xf32> to memref<1127424xf32, strided<[1], offset: ?>>
    func.call @conv_im2col(%s250, %ws_conv_col_1505280_s0, %c1505280) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_1505280_s0, %s0, %ws_conv_part_3010560_s0, %c31360, %c96, %c48) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<1505280xf32>, memref<4608xf32>, memref<3010560xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_3010560_s0, %s251, %s1, %c3010560) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<3010560xf32>, memref<3010560xf32>, memref<96xf32>, index) -> ()
    func.call @tensor_op(%s251, %ws_layernorm_pack_3010560_s1, %c3010560) {kcert.stage = "s1_archived_layernorm_stats_0"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @layernorm_stats(%ws_layernorm_pack_3010560_s1, %s253, %s254, %c31360) {kcert.stage = "s1_archived_layernorm_stats_1"} : (memref<3010560xf32>, memref<31360xf32>, memref<31360xf32>, index) -> ()
    func.call @tensor_op(%s251, %ws_layernorm_pack_3010560_s2, %c3010560) {kcert.stage = "s2_archived_layernorm_apply_0"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @layernorm_apply(%ws_layernorm_pack_3010560_s2, %s2, %s3, %s253, %s254, %s252, %c3010560) {kcert.stage = "s2_archived_layernorm_apply_1"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<31360xf32>, memref<31360xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_0(%s252, %s255, %c3010560) {kcert.stage = "s3_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @zeros(%s256, %c96) {kcert.stage = "s4_archived_misc"} : (memref<96xf32>, index) -> ()
    func.call @cat(%s7, %s256, %s8, %s257, %c288) {kcert.stage = "s5_archived_cat"} : (memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<288xf32>, index) -> ()
    func.call @split_partials_0(%s255, %s12, %s258, %s257, %c31360, %c288, %c96) {kcert.stage = "s6_archived_gemm_splitk"} : (memref<3010560xf32>, memref<27648xf32>, memref<9031680xf32>, memref<288xf32>, index, index, index) -> ()
    func.call @reduce(%sv_s258_0, %s259, %c1) {kcert.stage = "s7_archived_reduce"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_1(%s259, %s260, %c94080) {kcert.stage = "s8_archived_elementwise"} : (memref<94080xf32>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s258_0, %s260, %s261, %c3010560) {kcert.stage = "s9_archived_elementwise"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, memref<3010560xf32>, index) -> ()
    func.call @reduce(%sv_s258_96, %s262, %c1) {kcert.stage = "s10_archived_reduce"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_1(%s262, %s263, %c94080) {kcert.stage = "s11_archived_elementwise"} : (memref<94080xf32>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s258_96, %s263, %s264, %c3010560) {kcert.stage = "s12_archived_elementwise"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_3(%s261, %s265, %c3010560) {kcert.stage = "s13_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_4(%s264, %s266, %c3010560) {kcert.stage = "s14_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @l3_bmm(%s265, %s266, %s267, %c94080, %c49, %c32) {kcert.stage = "s15_archived_bmm_lanes"} : (memref<3010560xf32>, memref<3010560xf32>, memref<4609920xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s268, %s269, %c1) {kcert.stage = "s16_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_6(%s6, %s269, %s270, %c3) {kcert.stage = "s17_archived_elementwise"} : (memref<3xf32>, memref<1xf32>, memref<3xf32>, index) -> ()
    func.call @tensor_op_7(%s270, %s271, %c3) {kcert.stage = "s18_archived_elementwise"} : (memref<3xf32>, memref<3xf32>, index) -> ()
    func.call @tensor_op_8(%s267, %s271, %s272, %c4609920) {kcert.stage = "s19_archived_elementwise"} : (memref<4609920xf32>, memref<3xf32>, memref<4609920xf32>, index) -> ()
    func.call @l3_addmm(%s221, %s9, %s273, %s10, %c169, %c512, %c2) {kcert.stage = "s20_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_0(%s273, %s11, %s274, %c169, %c3, %c512) {kcert.stage = "s22_archived_bmm_lanes"} : (memref<86528xf32>, memref<1536xf32>, memref<507xf32>, index, index, index) -> ()
    func.call @index_rows(%s274, %s222, %s275, %c2401) {kcert.stage = "s23_archived_misc"} : (memref<507xf32>, memref<2401xi64>, memref<7203xf32>, index) -> ()
    func.call @tensor_op_9(%s275, %s277, %c7203) {kcert.stage = "s24_archived_elementwise"} : (memref<7203xf32>, memref<7203xf32>, index) -> ()
    func.call @tensor_op_10(%s277, %s278, %c7203) {kcert.stage = "s26_archived_elementwise"} : (memref<7203xf32>, memref<7203xf32>, index) -> ()
    func.call @tensor_op_11(%s272, %s278, %s279, %c4609920) {kcert.stage = "s27_archived_elementwise"} : (memref<4609920xf32>, memref<7203xf32>, memref<4609920xf32>, index) -> ()
    func.call @softmax_partial(%s279, %ws_softmax_658560_pm_s28, %ws_softmax_658560_ps_s28, %c94080) {kcert.stage = "s28_archived_softmax_online_0"} : (memref<4609920xf32>, memref<658560xf32>, memref<658560xf32>, index) -> ()
    func.call @softmax_combine(%ws_softmax_658560_pm_s28, %ws_softmax_658560_ps_s28, %softmax_62_maximum, %softmax_62_total, %c94080) {kcert.stage = "s28_archived_softmax_online_1"} : (memref<658560xf32>, memref<658560xf32>, memref<94080xf32>, memref<94080xf32>, index) -> ()
    func.call @softmax_apply(%s279, %softmax_62_maximum, %softmax_62_total, %s280, %c4609920) {kcert.stage = "s29_archived_softmax_apply"} : (memref<4609920xf32>, memref<94080xf32>, memref<94080xf32>, memref<4609920xf32>, index) -> ()
    func.call @tensor_op_12(%sv_s258_192, %s281, %c3010560) {kcert.stage = "s30_archived_elementwise"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<3010560xf32>, index) -> ()
    func.call @l3_bmm_1(%s280, %s281, %s282, %c94080, %c32, %c49) {kcert.stage = "s31_archived_bmm_lanes"} : (memref<4609920xf32>, memref<3010560xf32>, memref<3010560xf32>, index, index, index) -> ()
    func.call @tensor_op_13(%s282, %s283, %c3010560) {kcert.stage = "s32_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @l3_addmm_0(%s283, %s13, %s284, %s14, %c31360, %c96, %c96) {kcert.stage = "s33_archived_gemm_tiles"} : (memref<3010560xf32>, memref<9216xf32>, memref<3010560xf32>, memref<96xf32>, index, index, index) -> ()
    func.call @tensor_op_14(%s284, %s285, %c3010560) {kcert.stage = "s34_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @layernorm_row(%s285, %s4, %s5, %s286, %c31360) {kcert.stage = "s35_archived_layernorm_row"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_15(%s252, %s286, %s289, %c3010560) {kcert.stage = "s37_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_1(%s289, %s17, %s290, %s18, %c31360, %c384, %c96) {kcert.stage = "s38_archived_gemm_splitk"} : (memref<3010560xf32>, memref<36864xf32>, memref<12042240xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_16(%s290, %s291, %c12042240) {kcert.stage = "s39_archived_elementwise"} : (memref<12042240xf32>, memref<12042240xf32>, index) -> ()
    func.call @split_partials_2(%s291, %s19, %ws_s292_6021120_s40, %c62720, %c96, %c192) {kcert.stage = "s40_archived_gemm_splitk_0"} : (memref<12042240xf32>, memref<36864xf32>, memref<6021120xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s292_6021120_s40, %s292, %s20, %c31360) {kcert.stage = "s40_archived_gemm_splitk_1"} : (memref<6021120xf32>, memref<3010560xf32>, memref<96xf32>, index) -> ()
    func.call @layernorm_row(%s292, %s15, %s16, %s293, %c31360) {kcert.stage = "s41_archived_layernorm_row"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_15(%s289, %s293, %s296, %c3010560) {kcert.stage = "s43_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @roll(%s296, %s297, %c3010560) {kcert.stage = "s44_archived_misc"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_0(%s297, %s298, %c3010560) {kcert.stage = "s45_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @zeros(%s299, %c96) {kcert.stage = "s46_archived_misc"} : (memref<96xf32>, index) -> ()
    func.call @cat(%s24, %s299, %s25, %s300, %c288) {kcert.stage = "s47_archived_cat"} : (memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<288xf32>, index) -> ()
    func.call @split_partials_0(%s298, %s29, %s301, %s300, %c31360, %c288, %c96) {kcert.stage = "s48_archived_gemm_splitk"} : (memref<3010560xf32>, memref<27648xf32>, memref<9031680xf32>, memref<288xf32>, index, index, index) -> ()
    func.call @reduce(%sv_s301_0, %s302, %c1) {kcert.stage = "s49_archived_reduce"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_1(%s302, %s303, %c94080) {kcert.stage = "s50_archived_elementwise"} : (memref<94080xf32>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s301_0, %s303, %s304, %c3010560) {kcert.stage = "s51_archived_elementwise"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, memref<3010560xf32>, index) -> ()
    func.call @reduce(%sv_s301_96, %s305, %c1) {kcert.stage = "s52_archived_reduce"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_1(%s305, %s306, %c94080) {kcert.stage = "s53_archived_elementwise"} : (memref<94080xf32>, memref<94080xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s301_96, %s306, %s307, %c3010560) {kcert.stage = "s54_archived_elementwise"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<94080xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_3(%s304, %s308, %c3010560) {kcert.stage = "s55_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_4(%s307, %s309, %c3010560) {kcert.stage = "s56_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @l3_bmm(%s308, %s309, %s310, %c94080, %c49, %c32) {kcert.stage = "s57_archived_bmm_lanes"} : (memref<3010560xf32>, memref<3010560xf32>, memref<4609920xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s311, %s312, %c1) {kcert.stage = "s58_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_6(%s23, %s312, %s313, %c3) {kcert.stage = "s59_archived_elementwise"} : (memref<3xf32>, memref<1xf32>, memref<3xf32>, index) -> ()
    func.call @tensor_op_7(%s313, %s314, %c3) {kcert.stage = "s60_archived_elementwise"} : (memref<3xf32>, memref<3xf32>, index) -> ()
    func.call @tensor_op_8(%s310, %s314, %s315, %c4609920) {kcert.stage = "s61_archived_elementwise"} : (memref<4609920xf32>, memref<3xf32>, memref<4609920xf32>, index) -> ()
    func.call @l3_addmm(%s224, %s26, %s316, %s27, %c169, %c512, %c2) {kcert.stage = "s62_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_0(%s316, %s28, %s317, %c169, %c3, %c512) {kcert.stage = "s64_archived_bmm_lanes"} : (memref<86528xf32>, memref<1536xf32>, memref<507xf32>, index, index, index) -> ()
    func.call @index_rows(%s317, %s225, %s318, %c2401) {kcert.stage = "s65_archived_misc"} : (memref<507xf32>, memref<2401xi64>, memref<7203xf32>, index) -> ()
    func.call @tensor_op_9(%s318, %s320, %c7203) {kcert.stage = "s66_archived_elementwise"} : (memref<7203xf32>, memref<7203xf32>, index) -> ()
    func.call @tensor_op_10(%s320, %s321, %c7203) {kcert.stage = "s68_archived_elementwise"} : (memref<7203xf32>, memref<7203xf32>, index) -> ()
    func.call @tensor_op_11(%s315, %s321, %s322, %c4609920) {kcert.stage = "s69_archived_elementwise"} : (memref<4609920xf32>, memref<7203xf32>, memref<4609920xf32>, index) -> ()
    func.call @tensor_op_17(%s322, %s223, %s323, %c4609920) {kcert.stage = "s70_archived_elementwise"} : (memref<4609920xf32>, memref<153664xf32>, memref<4609920xf32>, index) -> ()
    func.call @softmax_partial(%s323, %ws_softmax_658560_pm_s71, %ws_softmax_658560_ps_s71, %c94080) {kcert.stage = "s71_archived_softmax_online_0"} : (memref<4609920xf32>, memref<658560xf32>, memref<658560xf32>, index) -> ()
    func.call @softmax_combine(%ws_softmax_658560_pm_s71, %ws_softmax_658560_ps_s71, %softmax_160_maximum, %softmax_160_total, %c94080) {kcert.stage = "s71_archived_softmax_online_1"} : (memref<658560xf32>, memref<658560xf32>, memref<94080xf32>, memref<94080xf32>, index) -> ()
    func.call @softmax_apply(%s323, %softmax_160_maximum, %softmax_160_total, %s324, %c4609920) {kcert.stage = "s72_archived_softmax_apply"} : (memref<4609920xf32>, memref<94080xf32>, memref<94080xf32>, memref<4609920xf32>, index) -> ()
    func.call @tensor_op_12(%sv_s301_192, %s325, %c3010560) {kcert.stage = "s73_archived_elementwise"} : (memref<9031488xf32, strided<[1], offset: ?>>, memref<3010560xf32>, index) -> ()
    func.call @l3_bmm_1(%s324, %s325, %s326, %c94080, %c32, %c49) {kcert.stage = "s74_archived_bmm_lanes"} : (memref<4609920xf32>, memref<3010560xf32>, memref<3010560xf32>, index, index, index) -> ()
    func.call @tensor_op_13(%s326, %s327, %c3010560) {kcert.stage = "s75_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @l3_addmm_0(%s327, %s30, %s328, %s31, %c31360, %c96, %c96) {kcert.stage = "s76_archived_gemm_tiles"} : (memref<3010560xf32>, memref<9216xf32>, memref<3010560xf32>, memref<96xf32>, index, index, index) -> ()
    func.call @tensor_op_14(%s328, %s329, %c3010560) {kcert.stage = "s77_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @roll_0(%s329, %s330, %c3010560) {kcert.stage = "s78_archived_misc"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @layernorm_row(%s330, %s21, %s22, %s331, %c31360) {kcert.stage = "s79_archived_layernorm_row"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_15(%s296, %s331, %s334, %c3010560) {kcert.stage = "s81_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_1(%s334, %s34, %s335, %s35, %c31360, %c384, %c96) {kcert.stage = "s82_archived_gemm_splitk"} : (memref<3010560xf32>, memref<36864xf32>, memref<12042240xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_16(%s335, %s336, %c12042240) {kcert.stage = "s83_archived_elementwise"} : (memref<12042240xf32>, memref<12042240xf32>, index) -> ()
    func.call @split_partials_2(%s336, %s36, %ws_s337_6021120_s84, %c62720, %c96, %c192) {kcert.stage = "s84_archived_gemm_splitk_0"} : (memref<12042240xf32>, memref<36864xf32>, memref<6021120xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s337_6021120_s84, %s337, %s37, %c31360) {kcert.stage = "s84_archived_gemm_splitk_1"} : (memref<6021120xf32>, memref<3010560xf32>, memref<96xf32>, index) -> ()
    func.call @layernorm_row(%s337, %s32, %s33, %s338, %c31360) {kcert.stage = "s85_archived_layernorm_row"} : (memref<3010560xf32>, memref<96xf32>, memref<96xf32>, memref<3010560xf32>, index) -> ()
    func.call @tensor_op_15(%s334, %s338, %s341, %c3010560) {kcert.stage = "s87_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @cat_strided(%sv_s341_0, %sv_s341_5376, %sv_s341_96, %sv_s341_5472, %s342, %c3010560) {kcert.stage = "s88_archived_cat"} : (memref<3005088xf32, strided<[1], offset: ?>>, memref<3005088xf32, strided<[1], offset: ?>>, memref<3005088xf32, strided<[1], offset: ?>>, memref<3005088xf32, strided<[1], offset: ?>>, memref<3010560xf32>, index) -> ()
    func.call @l3_bmm_2(%s342, %s38, %s343, %c7840, %c192, %c384) {kcert.stage = "s89_archived_bmm_single"} : (memref<3010560xf32>, memref<73728xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @layernorm_row_0(%s343, %s39, %s40, %s344, %c7840) {kcert.stage = "s90_archived_layernorm_row"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_18(%s344, %s347, %c1505280) {kcert.stage = "s92_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @zeros_0(%s348, %c192) {kcert.stage = "s93_archived_misc"} : (memref<192xf32>, index) -> ()
    func.call @cat_0(%s44, %s348, %s45, %s349, %c576) {kcert.stage = "s94_archived_cat"} : (memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<576xf32>, index) -> ()
    func.call @split_partials_3(%s347, %s49, %s350, %s349, %c7840, %c576, %c192) {kcert.stage = "s95_archived_gemm_splitk"} : (memref<1505280xf32>, memref<110592xf32>, memref<4515840xf32>, memref<576xf32>, index, index, index) -> ()
    func.call @reduce_0(%sv_s350_0, %s351, %c1) {kcert.stage = "s96_archived_reduce"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_19(%s351, %s352, %c47040) {kcert.stage = "s97_archived_elementwise"} : (memref<47040xf32>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_20(%sv_s350_0, %s352, %s353, %c1505280) {kcert.stage = "s98_archived_elementwise"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, memref<1505280xf32>, index) -> ()
    func.call @reduce_0(%sv_s350_192, %s354, %c1) {kcert.stage = "s99_archived_reduce"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_19(%s354, %s355, %c47040) {kcert.stage = "s100_archived_elementwise"} : (memref<47040xf32>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_20(%sv_s350_192, %s355, %s356, %c1505280) {kcert.stage = "s101_archived_elementwise"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_21(%s353, %s357, %c1505280) {kcert.stage = "s102_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_22(%s356, %s358, %c1505280) {kcert.stage = "s103_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @l3_bmm_3(%s357, %s358, %s359, %c47040, %c49, %c32) {kcert.stage = "s104_archived_bmm_lanes"} : (memref<1505280xf32>, memref<1505280xf32>, memref<2304960xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s360, %s361, %c1) {kcert.stage = "s105_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_23(%s43, %s361, %s362, %c6) {kcert.stage = "s106_archived_elementwise"} : (memref<6xf32>, memref<1xf32>, memref<6xf32>, index) -> ()
    func.call @tensor_op_24(%s362, %s363, %c6) {kcert.stage = "s107_archived_elementwise"} : (memref<6xf32>, memref<6xf32>, index) -> ()
    func.call @tensor_op_25(%s359, %s363, %s364, %c2304960) {kcert.stage = "s108_archived_elementwise"} : (memref<2304960xf32>, memref<6xf32>, memref<2304960xf32>, index) -> ()
    func.call @l3_addmm(%s226, %s46, %s365, %s47, %c169, %c512, %c2) {kcert.stage = "s109_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_4(%s365, %s48, %s366, %c169, %c6, %c512) {kcert.stage = "s111_archived_bmm_lanes"} : (memref<86528xf32>, memref<3072xf32>, memref<1014xf32>, index, index, index) -> ()
    func.call @index_rows_0(%s366, %s227, %s367, %c2401) {kcert.stage = "s112_archived_misc"} : (memref<1014xf32>, memref<2401xi64>, memref<14406xf32>, index) -> ()
    func.call @tensor_op_26(%s367, %s369, %c14406) {kcert.stage = "s113_archived_elementwise"} : (memref<14406xf32>, memref<14406xf32>, index) -> ()
    func.call @tensor_op_27(%s369, %s370, %c14406) {kcert.stage = "s115_archived_elementwise"} : (memref<14406xf32>, memref<14406xf32>, index) -> ()
    func.call @tensor_op_28(%s364, %s370, %s371, %c2304960) {kcert.stage = "s116_archived_elementwise"} : (memref<2304960xf32>, memref<14406xf32>, memref<2304960xf32>, index) -> ()
    func.call @softmax_partial_0(%s371, %ws_softmax_329280_pm_s117, %ws_softmax_329280_ps_s117, %c47040) {kcert.stage = "s117_archived_softmax_online_0"} : (memref<2304960xf32>, memref<329280xf32>, memref<329280xf32>, index) -> ()
    func.call @softmax_combine_0(%ws_softmax_329280_pm_s117, %ws_softmax_329280_ps_s117, %softmax_269_maximum, %softmax_269_total, %c47040) {kcert.stage = "s117_archived_softmax_online_1"} : (memref<329280xf32>, memref<329280xf32>, memref<47040xf32>, memref<47040xf32>, index) -> ()
    func.call @softmax_apply_0(%s371, %softmax_269_maximum, %softmax_269_total, %s372, %c2304960) {kcert.stage = "s118_archived_softmax_apply"} : (memref<2304960xf32>, memref<47040xf32>, memref<47040xf32>, memref<2304960xf32>, index) -> ()
    func.call @tensor_op_29(%sv_s350_384, %s373, %c1505280) {kcert.stage = "s119_archived_elementwise"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<1505280xf32>, index) -> ()
    func.call @l3_bmm_5(%s372, %s373, %s374, %c47040, %c32, %c49) {kcert.stage = "s120_archived_bmm_lanes"} : (memref<2304960xf32>, memref<1505280xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @tensor_op_30(%s374, %s375, %c1505280) {kcert.stage = "s121_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials_4(%s375, %s50, %s376, %s51, %c7840, %c192, %c192) {kcert.stage = "s122_archived_gemm_splitk"} : (memref<1505280xf32>, memref<36864xf32>, memref<1505280xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @tensor_op_31(%s376, %s377, %c1505280) {kcert.stage = "s123_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @layernorm_row_0(%s377, %s41, %s42, %s378, %c7840) {kcert.stage = "s124_archived_layernorm_row"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_32(%s344, %s378, %s381, %c1505280) {kcert.stage = "s126_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials_5(%s381, %s54, %s382, %s55, %c7840, %c768, %c192) {kcert.stage = "s127_archived_gemm_splitk"} : (memref<1505280xf32>, memref<147456xf32>, memref<6021120xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op_33(%s382, %s383, %c6021120) {kcert.stage = "s128_archived_elementwise"} : (memref<6021120xf32>, memref<6021120xf32>, index) -> ()
    func.call @split_partials_6(%s383, %s56, %s384, %s57, %c7840, %c192, %c768) {kcert.stage = "s129_archived_gemm_splitk"} : (memref<6021120xf32>, memref<147456xf32>, memref<1505280xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @layernorm_row_0(%s384, %s52, %s53, %s385, %c7840) {kcert.stage = "s130_archived_layernorm_row"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_32(%s381, %s385, %s388, %c1505280) {kcert.stage = "s132_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @roll_1(%s388, %s389, %c1505280) {kcert.stage = "s133_archived_misc"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_18(%s389, %s390, %c1505280) {kcert.stage = "s134_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @zeros_0(%s391, %c192) {kcert.stage = "s135_archived_misc"} : (memref<192xf32>, index) -> ()
    func.call @cat_0(%s61, %s391, %s62, %s392, %c576) {kcert.stage = "s136_archived_cat"} : (memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<576xf32>, index) -> ()
    func.call @split_partials_3(%s390, %s66, %s393, %s392, %c7840, %c576, %c192) {kcert.stage = "s137_archived_gemm_splitk"} : (memref<1505280xf32>, memref<110592xf32>, memref<4515840xf32>, memref<576xf32>, index, index, index) -> ()
    func.call @reduce_0(%sv_s393_0, %s394, %c1) {kcert.stage = "s138_archived_reduce"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_19(%s394, %s395, %c47040) {kcert.stage = "s139_archived_elementwise"} : (memref<47040xf32>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_20(%sv_s393_0, %s395, %s396, %c1505280) {kcert.stage = "s140_archived_elementwise"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, memref<1505280xf32>, index) -> ()
    func.call @reduce_0(%sv_s393_192, %s397, %c1) {kcert.stage = "s141_archived_reduce"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_19(%s397, %s398, %c47040) {kcert.stage = "s142_archived_elementwise"} : (memref<47040xf32>, memref<47040xf32>, index) -> ()
    func.call @tensor_op_20(%sv_s393_192, %s398, %s399, %c1505280) {kcert.stage = "s143_archived_elementwise"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<47040xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_21(%s396, %s400, %c1505280) {kcert.stage = "s144_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_22(%s399, %s401, %c1505280) {kcert.stage = "s145_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @l3_bmm_3(%s400, %s401, %s402, %c47040, %c49, %c32) {kcert.stage = "s146_archived_bmm_lanes"} : (memref<1505280xf32>, memref<1505280xf32>, memref<2304960xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s403, %s404, %c1) {kcert.stage = "s147_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_23(%s60, %s404, %s405, %c6) {kcert.stage = "s148_archived_elementwise"} : (memref<6xf32>, memref<1xf32>, memref<6xf32>, index) -> ()
    func.call @tensor_op_24(%s405, %s406, %c6) {kcert.stage = "s149_archived_elementwise"} : (memref<6xf32>, memref<6xf32>, index) -> ()
    func.call @tensor_op_25(%s402, %s406, %s407, %c2304960) {kcert.stage = "s150_archived_elementwise"} : (memref<2304960xf32>, memref<6xf32>, memref<2304960xf32>, index) -> ()
    func.call @l3_addmm(%s229, %s63, %s408, %s64, %c169, %c512, %c2) {kcert.stage = "s151_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_4(%s408, %s65, %s409, %c169, %c6, %c512) {kcert.stage = "s153_archived_bmm_lanes"} : (memref<86528xf32>, memref<3072xf32>, memref<1014xf32>, index, index, index) -> ()
    func.call @index_rows_0(%s409, %s230, %s410, %c2401) {kcert.stage = "s154_archived_misc"} : (memref<1014xf32>, memref<2401xi64>, memref<14406xf32>, index) -> ()
    func.call @tensor_op_26(%s410, %s412, %c14406) {kcert.stage = "s155_archived_elementwise"} : (memref<14406xf32>, memref<14406xf32>, index) -> ()
    func.call @tensor_op_27(%s412, %s413, %c14406) {kcert.stage = "s157_archived_elementwise"} : (memref<14406xf32>, memref<14406xf32>, index) -> ()
    func.call @tensor_op_28(%s407, %s413, %s414, %c2304960) {kcert.stage = "s158_archived_elementwise"} : (memref<2304960xf32>, memref<14406xf32>, memref<2304960xf32>, index) -> ()
    func.call @tensor_op_34(%s414, %s228, %s415, %c2304960) {kcert.stage = "s159_archived_elementwise"} : (memref<2304960xf32>, memref<38416xf32>, memref<2304960xf32>, index) -> ()
    func.call @softmax_partial_0(%s415, %ws_softmax_329280_pm_s160, %ws_softmax_329280_ps_s160, %c47040) {kcert.stage = "s160_archived_softmax_online_0"} : (memref<2304960xf32>, memref<329280xf32>, memref<329280xf32>, index) -> ()
    func.call @softmax_combine_0(%ws_softmax_329280_pm_s160, %ws_softmax_329280_ps_s160, %softmax_367_maximum, %softmax_367_total, %c47040) {kcert.stage = "s160_archived_softmax_online_1"} : (memref<329280xf32>, memref<329280xf32>, memref<47040xf32>, memref<47040xf32>, index) -> ()
    func.call @softmax_apply_0(%s415, %softmax_367_maximum, %softmax_367_total, %s416, %c2304960) {kcert.stage = "s161_archived_softmax_apply"} : (memref<2304960xf32>, memref<47040xf32>, memref<47040xf32>, memref<2304960xf32>, index) -> ()
    func.call @tensor_op_29(%sv_s393_384, %s417, %c1505280) {kcert.stage = "s162_archived_elementwise"} : (memref<4515456xf32, strided<[1], offset: ?>>, memref<1505280xf32>, index) -> ()
    func.call @l3_bmm_5(%s416, %s417, %s418, %c47040, %c32, %c49) {kcert.stage = "s163_archived_bmm_lanes"} : (memref<2304960xf32>, memref<1505280xf32>, memref<1505280xf32>, index, index, index) -> ()
    func.call @tensor_op_30(%s418, %s419, %c1505280) {kcert.stage = "s164_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials_4(%s419, %s67, %s420, %s68, %c7840, %c192, %c192) {kcert.stage = "s165_archived_gemm_splitk"} : (memref<1505280xf32>, memref<36864xf32>, memref<1505280xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @tensor_op_31(%s420, %s421, %c1505280) {kcert.stage = "s166_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @roll_2(%s421, %s422, %c1505280) {kcert.stage = "s167_archived_misc"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @layernorm_row_0(%s422, %s58, %s59, %s423, %c7840) {kcert.stage = "s168_archived_layernorm_row"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_32(%s388, %s423, %s426, %c1505280) {kcert.stage = "s170_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials_5(%s426, %s71, %s427, %s72, %c7840, %c768, %c192) {kcert.stage = "s171_archived_gemm_splitk"} : (memref<1505280xf32>, memref<147456xf32>, memref<6021120xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op_33(%s427, %s428, %c6021120) {kcert.stage = "s172_archived_elementwise"} : (memref<6021120xf32>, memref<6021120xf32>, index) -> ()
    func.call @split_partials_6(%s428, %s73, %s429, %s74, %c7840, %c192, %c768) {kcert.stage = "s173_archived_gemm_splitk"} : (memref<6021120xf32>, memref<147456xf32>, memref<1505280xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @layernorm_row_0(%s429, %s69, %s70, %s430, %c7840) {kcert.stage = "s174_archived_layernorm_row"} : (memref<1505280xf32>, memref<192xf32>, memref<192xf32>, memref<1505280xf32>, index) -> ()
    func.call @tensor_op_32(%s426, %s430, %s433, %c1505280) {kcert.stage = "s176_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @cat_strided_0(%sv_s433_0, %sv_s433_5376, %sv_s433_192, %sv_s433_5568, %s434, %c1505280) {kcert.stage = "s177_archived_cat"} : (memref<1499712xf32, strided<[1], offset: ?>>, memref<1499712xf32, strided<[1], offset: ?>>, memref<1499712xf32, strided<[1], offset: ?>>, memref<1499712xf32, strided<[1], offset: ?>>, memref<1505280xf32>, index) -> ()
    func.call @l3_bmm_6(%s434, %s75, %s435, %c1960, %c384, %c768) {kcert.stage = "s178_archived_bmm_single"} : (memref<1505280xf32>, memref<294912xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s435, %s76, %s77, %s436, %c1960) {kcert.stage = "s179_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_35(%s436, %s439, %c752640) {kcert.stage = "s181_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @zeros_1(%s440, %c384) {kcert.stage = "s182_archived_misc"} : (memref<384xf32>, index) -> ()
    func.call @cat_1(%s81, %s440, %s82, %s441, %c1152) {kcert.stage = "s183_archived_cat"} : (memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<1152xf32>, index) -> ()
    func.call @split_partials_7(%s439, %s86, %s442, %s441, %c1960, %c1152, %c384) {kcert.stage = "s184_archived_gemm_splitk"} : (memref<752640xf32>, memref<442368xf32>, memref<2257920xf32>, memref<1152xf32>, index, index, index) -> ()
    func.call @reduce_1(%sv_s442_0, %s443, %c1) {kcert.stage = "s185_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s443, %s444, %c23520) {kcert.stage = "s186_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s442_0, %s444, %s445, %c752640) {kcert.stage = "s187_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @reduce_1(%sv_s442_384, %s446, %c1) {kcert.stage = "s188_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s446, %s447, %c23520) {kcert.stage = "s189_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s442_384, %s447, %s448, %c752640) {kcert.stage = "s190_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_38(%s445, %s449, %c752640) {kcert.stage = "s191_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_39(%s448, %s450, %c752640) {kcert.stage = "s192_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_7(%s449, %s450, %s451, %c23520, %c49, %c32) {kcert.stage = "s193_archived_bmm_lanes"} : (memref<752640xf32>, memref<752640xf32>, memref<1152480xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s452, %s453, %c1) {kcert.stage = "s194_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_40(%s80, %s453, %s454, %c12) {kcert.stage = "s195_archived_elementwise"} : (memref<12xf32>, memref<1xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_41(%s454, %s455, %c12) {kcert.stage = "s196_archived_elementwise"} : (memref<12xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_42(%s451, %s455, %s456, %c1152480) {kcert.stage = "s197_archived_elementwise"} : (memref<1152480xf32>, memref<12xf32>, memref<1152480xf32>, index) -> ()
    func.call @l3_addmm(%s231, %s83, %s457, %s84, %c169, %c512, %c2) {kcert.stage = "s198_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_8(%s457, %s85, %s458, %c169, %c12, %c512) {kcert.stage = "s200_archived_bmm_lanes"} : (memref<86528xf32>, memref<6144xf32>, memref<2028xf32>, index, index, index) -> ()
    func.call @index_rows_1(%s458, %s232, %s459, %c2401) {kcert.stage = "s201_archived_misc"} : (memref<2028xf32>, memref<2401xi64>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_43(%s459, %s461, %c28812) {kcert.stage = "s202_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_44(%s461, %s462, %c28812) {kcert.stage = "s204_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_45(%s456, %s462, %s463, %c1152480) {kcert.stage = "s205_archived_elementwise"} : (memref<1152480xf32>, memref<28812xf32>, memref<1152480xf32>, index) -> ()
    func.call @softmax_stats(%s463, %softmax_476_maximum, %softmax_476_total, %c23520) {kcert.stage = "s206_archived_softmax_stats"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @softmax_apply_1(%s463, %softmax_476_maximum, %softmax_476_total, %s464, %c1152480) {kcert.stage = "s207_archived_softmax_apply"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_46(%sv_s442_768, %s465, %c752640) {kcert.stage = "s208_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_9(%s464, %s465, %s466, %c23520, %c32, %c49) {kcert.stage = "s209_archived_bmm_lanes"} : (memref<1152480xf32>, memref<752640xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @tensor_op_47(%s466, %s467, %c752640) {kcert.stage = "s210_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_8(%s467, %s87, %s468, %s88, %c1960, %c384, %c384) {kcert.stage = "s211_archived_gemm_splitk"} : (memref<752640xf32>, memref<147456xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_48(%s468, %s469, %c752640) {kcert.stage = "s212_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @layernorm_row_1(%s469, %s78, %s79, %s470, %c1960) {kcert.stage = "s213_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s436, %s470, %s473, %c752640) {kcert.stage = "s215_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_9(%s473, %s91, %s474, %s92, %c1960, %c1536, %c384) {kcert.stage = "s216_archived_gemm_splitk"} : (memref<752640xf32>, memref<589824xf32>, memref<3010560xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_50(%s474, %s475, %c3010560) {kcert.stage = "s217_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_10(%s475, %s93, %s476, %s94, %c1960, %c384, %c1536) {kcert.stage = "s218_archived_gemm_splitk"} : (memref<3010560xf32>, memref<589824xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s476, %s89, %s90, %s477, %c1960) {kcert.stage = "s219_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s473, %s477, %s480, %c752640) {kcert.stage = "s221_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @roll_3(%s480, %s481, %c752640) {kcert.stage = "s222_archived_misc"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_35(%s481, %s482, %c752640) {kcert.stage = "s223_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @zeros_1(%s483, %c384) {kcert.stage = "s224_archived_misc"} : (memref<384xf32>, index) -> ()
    func.call @cat_1(%s98, %s483, %s99, %s484, %c1152) {kcert.stage = "s225_archived_cat"} : (memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<1152xf32>, index) -> ()
    func.call @split_partials_7(%s482, %s103, %s485, %s484, %c1960, %c1152, %c384) {kcert.stage = "s226_archived_gemm_splitk"} : (memref<752640xf32>, memref<442368xf32>, memref<2257920xf32>, memref<1152xf32>, index, index, index) -> ()
    func.call @reduce_1(%sv_s485_0, %s486, %c1) {kcert.stage = "s227_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s486, %s487, %c23520) {kcert.stage = "s228_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s485_0, %s487, %s488, %c752640) {kcert.stage = "s229_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @reduce_1(%sv_s485_384, %s489, %c1) {kcert.stage = "s230_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s489, %s490, %c23520) {kcert.stage = "s231_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s485_384, %s490, %s491, %c752640) {kcert.stage = "s232_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_38(%s488, %s492, %c752640) {kcert.stage = "s233_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_39(%s491, %s493, %c752640) {kcert.stage = "s234_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_7(%s492, %s493, %s494, %c23520, %c49, %c32) {kcert.stage = "s235_archived_bmm_lanes"} : (memref<752640xf32>, memref<752640xf32>, memref<1152480xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s495, %s496, %c1) {kcert.stage = "s236_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_40(%s97, %s496, %s497, %c12) {kcert.stage = "s237_archived_elementwise"} : (memref<12xf32>, memref<1xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_41(%s497, %s498, %c12) {kcert.stage = "s238_archived_elementwise"} : (memref<12xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_42(%s494, %s498, %s499, %c1152480) {kcert.stage = "s239_archived_elementwise"} : (memref<1152480xf32>, memref<12xf32>, memref<1152480xf32>, index) -> ()
    func.call @l3_addmm(%s234, %s100, %s500, %s101, %c169, %c512, %c2) {kcert.stage = "s240_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_8(%s500, %s102, %s501, %c169, %c12, %c512) {kcert.stage = "s242_archived_bmm_lanes"} : (memref<86528xf32>, memref<6144xf32>, memref<2028xf32>, index, index, index) -> ()
    func.call @index_rows_1(%s501, %s235, %s502, %c2401) {kcert.stage = "s243_archived_misc"} : (memref<2028xf32>, memref<2401xi64>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_43(%s502, %s504, %c28812) {kcert.stage = "s244_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_44(%s504, %s505, %c28812) {kcert.stage = "s246_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_45(%s499, %s505, %s506, %c1152480) {kcert.stage = "s247_archived_elementwise"} : (memref<1152480xf32>, memref<28812xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_51(%s506, %s233, %s507, %c1152480) {kcert.stage = "s248_archived_elementwise"} : (memref<1152480xf32>, memref<9604xf32>, memref<1152480xf32>, index) -> ()
    func.call @softmax_stats(%s507, %softmax_574_maximum, %softmax_574_total, %c23520) {kcert.stage = "s249_archived_softmax_stats"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @softmax_apply_1(%s507, %softmax_574_maximum, %softmax_574_total, %s508, %c1152480) {kcert.stage = "s250_archived_softmax_apply"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_46(%sv_s485_768, %s509, %c752640) {kcert.stage = "s251_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_9(%s508, %s509, %s510, %c23520, %c32, %c49) {kcert.stage = "s252_archived_bmm_lanes"} : (memref<1152480xf32>, memref<752640xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @tensor_op_47(%s510, %s511, %c752640) {kcert.stage = "s253_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_8(%s511, %s104, %s512, %s105, %c1960, %c384, %c384) {kcert.stage = "s254_archived_gemm_splitk"} : (memref<752640xf32>, memref<147456xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_48(%s512, %s513, %c752640) {kcert.stage = "s255_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @roll_4(%s513, %s514, %c752640) {kcert.stage = "s256_archived_misc"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @layernorm_row_1(%s514, %s95, %s96, %s515, %c1960) {kcert.stage = "s257_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s480, %s515, %s518, %c752640) {kcert.stage = "s259_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_9(%s518, %s108, %s519, %s109, %c1960, %c1536, %c384) {kcert.stage = "s260_archived_gemm_splitk"} : (memref<752640xf32>, memref<589824xf32>, memref<3010560xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_50(%s519, %s520, %c3010560) {kcert.stage = "s261_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_10(%s520, %s110, %s521, %s111, %c1960, %c384, %c1536) {kcert.stage = "s262_archived_gemm_splitk"} : (memref<3010560xf32>, memref<589824xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s521, %s106, %s107, %s522, %c1960) {kcert.stage = "s263_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s518, %s522, %s525, %c752640) {kcert.stage = "s265_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_35(%s525, %s526, %c752640) {kcert.stage = "s266_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @zeros_1(%s527, %c384) {kcert.stage = "s267_archived_misc"} : (memref<384xf32>, index) -> ()
    func.call @cat_1(%s115, %s527, %s116, %s528, %c1152) {kcert.stage = "s268_archived_cat"} : (memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<1152xf32>, index) -> ()
    func.call @split_partials_7(%s526, %s120, %s529, %s528, %c1960, %c1152, %c384) {kcert.stage = "s269_archived_gemm_splitk"} : (memref<752640xf32>, memref<442368xf32>, memref<2257920xf32>, memref<1152xf32>, index, index, index) -> ()
    func.call @reduce_1(%sv_s529_0, %s530, %c1) {kcert.stage = "s270_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s530, %s531, %c23520) {kcert.stage = "s271_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s529_0, %s531, %s532, %c752640) {kcert.stage = "s272_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @reduce_1(%sv_s529_384, %s533, %c1) {kcert.stage = "s273_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s533, %s534, %c23520) {kcert.stage = "s274_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s529_384, %s534, %s535, %c752640) {kcert.stage = "s275_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_38(%s532, %s536, %c752640) {kcert.stage = "s276_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_39(%s535, %s537, %c752640) {kcert.stage = "s277_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_7(%s536, %s537, %s538, %c23520, %c49, %c32) {kcert.stage = "s278_archived_bmm_lanes"} : (memref<752640xf32>, memref<752640xf32>, memref<1152480xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s539, %s540, %c1) {kcert.stage = "s279_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_40(%s114, %s540, %s541, %c12) {kcert.stage = "s280_archived_elementwise"} : (memref<12xf32>, memref<1xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_41(%s541, %s542, %c12) {kcert.stage = "s281_archived_elementwise"} : (memref<12xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_42(%s538, %s542, %s543, %c1152480) {kcert.stage = "s282_archived_elementwise"} : (memref<1152480xf32>, memref<12xf32>, memref<1152480xf32>, index) -> ()
    func.call @l3_addmm(%s236, %s117, %s544, %s118, %c169, %c512, %c2) {kcert.stage = "s283_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_8(%s544, %s119, %s545, %c169, %c12, %c512) {kcert.stage = "s285_archived_bmm_lanes"} : (memref<86528xf32>, memref<6144xf32>, memref<2028xf32>, index, index, index) -> ()
    func.call @index_rows_1(%s545, %s237, %s546, %c2401) {kcert.stage = "s286_archived_misc"} : (memref<2028xf32>, memref<2401xi64>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_43(%s546, %s548, %c28812) {kcert.stage = "s287_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_44(%s548, %s549, %c28812) {kcert.stage = "s289_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_45(%s543, %s549, %s550, %c1152480) {kcert.stage = "s290_archived_elementwise"} : (memref<1152480xf32>, memref<28812xf32>, memref<1152480xf32>, index) -> ()
    func.call @softmax_stats(%s550, %softmax_667_maximum, %softmax_667_total, %c23520) {kcert.stage = "s291_archived_softmax_stats"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @softmax_apply_1(%s550, %softmax_667_maximum, %softmax_667_total, %s551, %c1152480) {kcert.stage = "s292_archived_softmax_apply"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_46(%sv_s529_768, %s552, %c752640) {kcert.stage = "s293_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_9(%s551, %s552, %s553, %c23520, %c32, %c49) {kcert.stage = "s294_archived_bmm_lanes"} : (memref<1152480xf32>, memref<752640xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @tensor_op_47(%s553, %s554, %c752640) {kcert.stage = "s295_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_8(%s554, %s121, %s555, %s122, %c1960, %c384, %c384) {kcert.stage = "s296_archived_gemm_splitk"} : (memref<752640xf32>, memref<147456xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_48(%s555, %s556, %c752640) {kcert.stage = "s297_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @layernorm_row_1(%s556, %s112, %s113, %s557, %c1960) {kcert.stage = "s298_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s525, %s557, %s560, %c752640) {kcert.stage = "s300_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_9(%s560, %s125, %s561, %s126, %c1960, %c1536, %c384) {kcert.stage = "s301_archived_gemm_splitk"} : (memref<752640xf32>, memref<589824xf32>, memref<3010560xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_50(%s561, %s562, %c3010560) {kcert.stage = "s302_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_10(%s562, %s127, %s563, %s128, %c1960, %c384, %c1536) {kcert.stage = "s303_archived_gemm_splitk"} : (memref<3010560xf32>, memref<589824xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s563, %s123, %s124, %s564, %c1960) {kcert.stage = "s304_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s560, %s564, %s567, %c752640) {kcert.stage = "s306_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @roll_3(%s567, %s568, %c752640) {kcert.stage = "s307_archived_misc"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_35(%s568, %s569, %c752640) {kcert.stage = "s308_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @zeros_1(%s570, %c384) {kcert.stage = "s309_archived_misc"} : (memref<384xf32>, index) -> ()
    func.call @cat_1(%s132, %s570, %s133, %s571, %c1152) {kcert.stage = "s310_archived_cat"} : (memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<1152xf32>, index) -> ()
    func.call @split_partials_7(%s569, %s137, %s572, %s571, %c1960, %c1152, %c384) {kcert.stage = "s311_archived_gemm_splitk"} : (memref<752640xf32>, memref<442368xf32>, memref<2257920xf32>, memref<1152xf32>, index, index, index) -> ()
    func.call @reduce_1(%sv_s572_0, %s573, %c1) {kcert.stage = "s312_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s573, %s574, %c23520) {kcert.stage = "s313_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s572_0, %s574, %s575, %c752640) {kcert.stage = "s314_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @reduce_1(%sv_s572_384, %s576, %c1) {kcert.stage = "s315_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s576, %s577, %c23520) {kcert.stage = "s316_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s572_384, %s577, %s578, %c752640) {kcert.stage = "s317_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_38(%s575, %s579, %c752640) {kcert.stage = "s318_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_39(%s578, %s580, %c752640) {kcert.stage = "s319_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_7(%s579, %s580, %s581, %c23520, %c49, %c32) {kcert.stage = "s320_archived_bmm_lanes"} : (memref<752640xf32>, memref<752640xf32>, memref<1152480xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s582, %s583, %c1) {kcert.stage = "s321_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_40(%s131, %s583, %s584, %c12) {kcert.stage = "s322_archived_elementwise"} : (memref<12xf32>, memref<1xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_41(%s584, %s585, %c12) {kcert.stage = "s323_archived_elementwise"} : (memref<12xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_42(%s581, %s585, %s586, %c1152480) {kcert.stage = "s324_archived_elementwise"} : (memref<1152480xf32>, memref<12xf32>, memref<1152480xf32>, index) -> ()
    func.call @l3_addmm(%s239, %s134, %s587, %s135, %c169, %c512, %c2) {kcert.stage = "s325_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_8(%s587, %s136, %s588, %c169, %c12, %c512) {kcert.stage = "s327_archived_bmm_lanes"} : (memref<86528xf32>, memref<6144xf32>, memref<2028xf32>, index, index, index) -> ()
    func.call @index_rows_1(%s588, %s240, %s589, %c2401) {kcert.stage = "s328_archived_misc"} : (memref<2028xf32>, memref<2401xi64>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_43(%s589, %s591, %c28812) {kcert.stage = "s329_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_44(%s591, %s592, %c28812) {kcert.stage = "s331_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_45(%s586, %s592, %s593, %c1152480) {kcert.stage = "s332_archived_elementwise"} : (memref<1152480xf32>, memref<28812xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_51(%s593, %s238, %s594, %c1152480) {kcert.stage = "s333_archived_elementwise"} : (memref<1152480xf32>, memref<9604xf32>, memref<1152480xf32>, index) -> ()
    func.call @softmax_stats(%s594, %softmax_765_maximum, %softmax_765_total, %c23520) {kcert.stage = "s334_archived_softmax_stats"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @softmax_apply_1(%s594, %softmax_765_maximum, %softmax_765_total, %s595, %c1152480) {kcert.stage = "s335_archived_softmax_apply"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_46(%sv_s572_768, %s596, %c752640) {kcert.stage = "s336_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_9(%s595, %s596, %s597, %c23520, %c32, %c49) {kcert.stage = "s337_archived_bmm_lanes"} : (memref<1152480xf32>, memref<752640xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @tensor_op_47(%s597, %s598, %c752640) {kcert.stage = "s338_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_8(%s598, %s138, %s599, %s139, %c1960, %c384, %c384) {kcert.stage = "s339_archived_gemm_splitk"} : (memref<752640xf32>, memref<147456xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_48(%s599, %s600, %c752640) {kcert.stage = "s340_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @roll_4(%s600, %s601, %c752640) {kcert.stage = "s341_archived_misc"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @layernorm_row_1(%s601, %s129, %s130, %s602, %c1960) {kcert.stage = "s342_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s567, %s602, %s605, %c752640) {kcert.stage = "s344_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_9(%s605, %s142, %s606, %s143, %c1960, %c1536, %c384) {kcert.stage = "s345_archived_gemm_splitk"} : (memref<752640xf32>, memref<589824xf32>, memref<3010560xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_50(%s606, %s607, %c3010560) {kcert.stage = "s346_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_10(%s607, %s144, %s608, %s145, %c1960, %c384, %c1536) {kcert.stage = "s347_archived_gemm_splitk"} : (memref<3010560xf32>, memref<589824xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s608, %s140, %s141, %s609, %c1960) {kcert.stage = "s348_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s605, %s609, %s612, %c752640) {kcert.stage = "s350_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_35(%s612, %s613, %c752640) {kcert.stage = "s351_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @zeros_1(%s614, %c384) {kcert.stage = "s352_archived_misc"} : (memref<384xf32>, index) -> ()
    func.call @cat_1(%s149, %s614, %s150, %s615, %c1152) {kcert.stage = "s353_archived_cat"} : (memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<1152xf32>, index) -> ()
    func.call @split_partials_7(%s613, %s154, %s616, %s615, %c1960, %c1152, %c384) {kcert.stage = "s354_archived_gemm_splitk"} : (memref<752640xf32>, memref<442368xf32>, memref<2257920xf32>, memref<1152xf32>, index, index, index) -> ()
    func.call @reduce_1(%sv_s616_0, %s617, %c1) {kcert.stage = "s355_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s617, %s618, %c23520) {kcert.stage = "s356_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s616_0, %s618, %s619, %c752640) {kcert.stage = "s357_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @reduce_1(%sv_s616_384, %s620, %c1) {kcert.stage = "s358_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s620, %s621, %c23520) {kcert.stage = "s359_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s616_384, %s621, %s622, %c752640) {kcert.stage = "s360_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_38(%s619, %s623, %c752640) {kcert.stage = "s361_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_39(%s622, %s624, %c752640) {kcert.stage = "s362_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_7(%s623, %s624, %s625, %c23520, %c49, %c32) {kcert.stage = "s363_archived_bmm_lanes"} : (memref<752640xf32>, memref<752640xf32>, memref<1152480xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s626, %s627, %c1) {kcert.stage = "s364_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_40(%s148, %s627, %s628, %c12) {kcert.stage = "s365_archived_elementwise"} : (memref<12xf32>, memref<1xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_41(%s628, %s629, %c12) {kcert.stage = "s366_archived_elementwise"} : (memref<12xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_42(%s625, %s629, %s630, %c1152480) {kcert.stage = "s367_archived_elementwise"} : (memref<1152480xf32>, memref<12xf32>, memref<1152480xf32>, index) -> ()
    func.call @l3_addmm(%s241, %s151, %s631, %s152, %c169, %c512, %c2) {kcert.stage = "s368_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_8(%s631, %s153, %s632, %c169, %c12, %c512) {kcert.stage = "s370_archived_bmm_lanes"} : (memref<86528xf32>, memref<6144xf32>, memref<2028xf32>, index, index, index) -> ()
    func.call @index_rows_1(%s632, %s242, %s633, %c2401) {kcert.stage = "s371_archived_misc"} : (memref<2028xf32>, memref<2401xi64>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_43(%s633, %s635, %c28812) {kcert.stage = "s372_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_44(%s635, %s636, %c28812) {kcert.stage = "s374_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_45(%s630, %s636, %s637, %c1152480) {kcert.stage = "s375_archived_elementwise"} : (memref<1152480xf32>, memref<28812xf32>, memref<1152480xf32>, index) -> ()
    func.call @softmax_stats(%s637, %softmax_858_maximum, %softmax_858_total, %c23520) {kcert.stage = "s376_archived_softmax_stats"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @softmax_apply_1(%s637, %softmax_858_maximum, %softmax_858_total, %s638, %c1152480) {kcert.stage = "s377_archived_softmax_apply"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_46(%sv_s616_768, %s639, %c752640) {kcert.stage = "s378_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_9(%s638, %s639, %s640, %c23520, %c32, %c49) {kcert.stage = "s379_archived_bmm_lanes"} : (memref<1152480xf32>, memref<752640xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @tensor_op_47(%s640, %s641, %c752640) {kcert.stage = "s380_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_8(%s641, %s155, %s642, %s156, %c1960, %c384, %c384) {kcert.stage = "s381_archived_gemm_splitk"} : (memref<752640xf32>, memref<147456xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_48(%s642, %s643, %c752640) {kcert.stage = "s382_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @layernorm_row_1(%s643, %s146, %s147, %s644, %c1960) {kcert.stage = "s383_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s612, %s644, %s647, %c752640) {kcert.stage = "s385_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_9(%s647, %s159, %s648, %s160, %c1960, %c1536, %c384) {kcert.stage = "s386_archived_gemm_splitk"} : (memref<752640xf32>, memref<589824xf32>, memref<3010560xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_50(%s648, %s649, %c3010560) {kcert.stage = "s387_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_10(%s649, %s161, %s650, %s162, %c1960, %c384, %c1536) {kcert.stage = "s388_archived_gemm_splitk"} : (memref<3010560xf32>, memref<589824xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s650, %s157, %s158, %s651, %c1960) {kcert.stage = "s389_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s647, %s651, %s654, %c752640) {kcert.stage = "s391_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @roll_3(%s654, %s655, %c752640) {kcert.stage = "s392_archived_misc"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_35(%s655, %s656, %c752640) {kcert.stage = "s393_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @zeros_1(%s657, %c384) {kcert.stage = "s394_archived_misc"} : (memref<384xf32>, index) -> ()
    func.call @cat_1(%s166, %s657, %s167, %s658, %c1152) {kcert.stage = "s395_archived_cat"} : (memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<1152xf32>, index) -> ()
    func.call @split_partials_7(%s656, %s171, %s659, %s658, %c1960, %c1152, %c384) {kcert.stage = "s396_archived_gemm_splitk"} : (memref<752640xf32>, memref<442368xf32>, memref<2257920xf32>, memref<1152xf32>, index, index, index) -> ()
    func.call @reduce_1(%sv_s659_0, %s660, %c1) {kcert.stage = "s397_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s660, %s661, %c23520) {kcert.stage = "s398_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s659_0, %s661, %s662, %c752640) {kcert.stage = "s399_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @reduce_1(%sv_s659_384, %s663, %c1) {kcert.stage = "s400_archived_reduce"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_36(%s663, %s664, %c23520) {kcert.stage = "s401_archived_elementwise"} : (memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @tensor_op_37(%sv_s659_384, %s664, %s665, %c752640) {kcert.stage = "s402_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<23520xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_38(%s662, %s666, %c752640) {kcert.stage = "s403_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_39(%s665, %s667, %c752640) {kcert.stage = "s404_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_7(%s666, %s667, %s668, %c23520, %c49, %c32) {kcert.stage = "s405_archived_bmm_lanes"} : (memref<752640xf32>, memref<752640xf32>, memref<1152480xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s669, %s670, %c1) {kcert.stage = "s406_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_40(%s165, %s670, %s671, %c12) {kcert.stage = "s407_archived_elementwise"} : (memref<12xf32>, memref<1xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_41(%s671, %s672, %c12) {kcert.stage = "s408_archived_elementwise"} : (memref<12xf32>, memref<12xf32>, index) -> ()
    func.call @tensor_op_42(%s668, %s672, %s673, %c1152480) {kcert.stage = "s409_archived_elementwise"} : (memref<1152480xf32>, memref<12xf32>, memref<1152480xf32>, index) -> ()
    func.call @l3_addmm(%s244, %s168, %s674, %s169, %c169, %c512, %c2) {kcert.stage = "s410_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_8(%s674, %s170, %s675, %c169, %c12, %c512) {kcert.stage = "s412_archived_bmm_lanes"} : (memref<86528xf32>, memref<6144xf32>, memref<2028xf32>, index, index, index) -> ()
    func.call @index_rows_1(%s675, %s245, %s676, %c2401) {kcert.stage = "s413_archived_misc"} : (memref<2028xf32>, memref<2401xi64>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_43(%s676, %s678, %c28812) {kcert.stage = "s414_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_44(%s678, %s679, %c28812) {kcert.stage = "s416_archived_elementwise"} : (memref<28812xf32>, memref<28812xf32>, index) -> ()
    func.call @tensor_op_45(%s673, %s679, %s680, %c1152480) {kcert.stage = "s417_archived_elementwise"} : (memref<1152480xf32>, memref<28812xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_51(%s680, %s243, %s681, %c1152480) {kcert.stage = "s418_archived_elementwise"} : (memref<1152480xf32>, memref<9604xf32>, memref<1152480xf32>, index) -> ()
    func.call @softmax_stats(%s681, %softmax_956_maximum, %softmax_956_total, %c23520) {kcert.stage = "s419_archived_softmax_stats"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, index) -> ()
    func.call @softmax_apply_1(%s681, %softmax_956_maximum, %softmax_956_total, %s682, %c1152480) {kcert.stage = "s420_archived_softmax_apply"} : (memref<1152480xf32>, memref<23520xf32>, memref<23520xf32>, memref<1152480xf32>, index) -> ()
    func.call @tensor_op_46(%sv_s659_768, %s683, %c752640) {kcert.stage = "s421_archived_elementwise"} : (memref<2257152xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_9(%s682, %s683, %s684, %c23520, %c32, %c49) {kcert.stage = "s422_archived_bmm_lanes"} : (memref<1152480xf32>, memref<752640xf32>, memref<752640xf32>, index, index, index) -> ()
    func.call @tensor_op_47(%s684, %s685, %c752640) {kcert.stage = "s423_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_8(%s685, %s172, %s686, %s173, %c1960, %c384, %c384) {kcert.stage = "s424_archived_gemm_splitk"} : (memref<752640xf32>, memref<147456xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @tensor_op_48(%s686, %s687, %c752640) {kcert.stage = "s425_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @roll_4(%s687, %s688, %c752640) {kcert.stage = "s426_archived_misc"} : (memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @layernorm_row_1(%s688, %s163, %s164, %s689, %c1960) {kcert.stage = "s427_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s654, %s689, %s692, %c752640) {kcert.stage = "s429_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @split_partials_9(%s692, %s176, %s693, %s177, %c1960, %c1536, %c384) {kcert.stage = "s430_archived_gemm_splitk"} : (memref<752640xf32>, memref<589824xf32>, memref<3010560xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_50(%s693, %s694, %c3010560) {kcert.stage = "s431_archived_elementwise"} : (memref<3010560xf32>, memref<3010560xf32>, index) -> ()
    func.call @split_partials_10(%s694, %s178, %s695, %s179, %c1960, %c384, %c1536) {kcert.stage = "s432_archived_gemm_splitk"} : (memref<3010560xf32>, memref<589824xf32>, memref<752640xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @layernorm_row_1(%s695, %s174, %s175, %s696, %c1960) {kcert.stage = "s433_archived_layernorm_row"} : (memref<752640xf32>, memref<384xf32>, memref<384xf32>, memref<752640xf32>, index) -> ()
    func.call @tensor_op_49(%s692, %s696, %s699, %c752640) {kcert.stage = "s435_archived_elementwise"} : (memref<752640xf32>, memref<752640xf32>, memref<752640xf32>, index) -> ()
    func.call @cat_strided_1(%sv_s699_0, %sv_s699_5376, %sv_s699_384, %sv_s699_5760, %s700, %c752640) {kcert.stage = "s436_archived_cat"} : (memref<746880xf32, strided<[1], offset: ?>>, memref<746880xf32, strided<[1], offset: ?>>, memref<746880xf32, strided<[1], offset: ?>>, memref<746880xf32, strided<[1], offset: ?>>, memref<752640xf32>, index) -> ()
    func.call @l3_bmm_10(%s700, %s180, %s701, %c490, %c768, %c1536) {kcert.stage = "s437_archived_bmm_single"} : (memref<752640xf32>, memref<1179648xf32>, memref<376320xf32>, index, index, index) -> ()
    func.call @layernorm_row_2(%s701, %s181, %s182, %s702, %c490) {kcert.stage = "s438_archived_layernorm_row"} : (memref<376320xf32>, memref<768xf32>, memref<768xf32>, memref<376320xf32>, index) -> ()
    func.call @zeros_2(%s705, %c768) {kcert.stage = "s440_archived_misc"} : (memref<768xf32>, index) -> ()
    func.call @cat_2(%s186, %s705, %s187, %s706, %c2304) {kcert.stage = "s441_archived_cat"} : (memref<768xf32>, memref<768xf32>, memref<768xf32>, memref<2304xf32>, index) -> ()
    func.call @split_partials_11(%s702, %s191, %s707, %s706, %c490, %c2304, %c768) {kcert.stage = "s442_archived_gemm_splitk"} : (memref<376320xf32>, memref<1769472xf32>, memref<1128960xf32>, memref<2304xf32>, index, index, index) -> ()
    func.call @reduce_2(%sv_s707_0, %s708, %c1) {kcert.stage = "s443_archived_reduce"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_52(%s708, %s709, %c11760) {kcert.stage = "s444_archived_elementwise"} : (memref<11760xf32>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_53(%sv_s707_0, %s709, %s710, %c376320) {kcert.stage = "s445_archived_elementwise"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, memref<376320xf32>, index) -> ()
    func.call @reduce_2(%sv_s707_768, %s711, %c1) {kcert.stage = "s446_archived_reduce"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_52(%s711, %s712, %c11760) {kcert.stage = "s447_archived_elementwise"} : (memref<11760xf32>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_53(%sv_s707_768, %s712, %s713, %c376320) {kcert.stage = "s448_archived_elementwise"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_54(%s710, %s714, %c376320) {kcert.stage = "s449_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_55(%s713, %s715, %c376320) {kcert.stage = "s450_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @l3_bmm_11(%s714, %s715, %s716, %c11760, %c49, %c32) {kcert.stage = "s451_archived_bmm_lanes"} : (memref<376320xf32>, memref<376320xf32>, memref<576240xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s717, %s718, %c1) {kcert.stage = "s452_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_56(%s185, %s718, %s719, %c24) {kcert.stage = "s453_archived_elementwise"} : (memref<24xf32>, memref<1xf32>, memref<24xf32>, index) -> ()
    func.call @tensor_op_57(%s719, %s720, %c24) {kcert.stage = "s454_archived_elementwise"} : (memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @tensor_op_58(%s716, %s720, %s721, %c576240) {kcert.stage = "s455_archived_elementwise"} : (memref<576240xf32>, memref<24xf32>, memref<576240xf32>, index) -> ()
    func.call @l3_addmm(%s246, %s188, %s722, %s189, %c169, %c512, %c2) {kcert.stage = "s456_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_12(%s722, %s190, %s723, %c169, %c24, %c512) {kcert.stage = "s458_archived_bmm_lanes"} : (memref<86528xf32>, memref<12288xf32>, memref<4056xf32>, index, index, index) -> ()
    func.call @index_rows_2(%s723, %s247, %s724, %c2401) {kcert.stage = "s459_archived_misc"} : (memref<4056xf32>, memref<2401xi64>, memref<57624xf32>, index) -> ()
    func.call @tensor_op_59(%s724, %s726, %c57624) {kcert.stage = "s460_archived_elementwise"} : (memref<57624xf32>, memref<57624xf32>, index) -> ()
    func.call @tensor_op_60(%s726, %s727, %c57624) {kcert.stage = "s462_archived_elementwise"} : (memref<57624xf32>, memref<57624xf32>, index) -> ()
    func.call @tensor_op_61(%s721, %s727, %s728, %c576240) {kcert.stage = "s463_archived_elementwise"} : (memref<576240xf32>, memref<57624xf32>, memref<576240xf32>, index) -> ()
    func.call @softmax_row(%s728, %s729, %c11760) {kcert.stage = "s464_archived_softmax_row"} : (memref<576240xf32>, memref<576240xf32>, index) -> ()
    func.call @tensor_op_62(%sv_s707_1536, %s730, %c376320) {kcert.stage = "s466_archived_elementwise"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<376320xf32>, index) -> ()
    func.call @l3_bmm_13(%s729, %s730, %s731, %c11760, %c32, %c49) {kcert.stage = "s467_archived_bmm_lanes"} : (memref<576240xf32>, memref<376320xf32>, memref<376320xf32>, index, index, index) -> ()
    func.call @tensor_op_63(%s731, %s732, %c376320) {kcert.stage = "s468_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @split_partials_12(%s732, %s192, %s733, %s193, %c490, %c768, %c768) {kcert.stage = "s469_archived_gemm_splitk"} : (memref<376320xf32>, memref<589824xf32>, memref<376320xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @layernorm_row_2(%s733, %s183, %s184, %s734, %c490) {kcert.stage = "s470_archived_layernorm_row"} : (memref<376320xf32>, memref<768xf32>, memref<768xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_64(%s702, %s734, %s737, %c376320) {kcert.stage = "s472_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @split_partials_13(%s737, %s196, %s738, %s197, %c490, %c3072, %c768) {kcert.stage = "s473_archived_gemm_splitk"} : (memref<376320xf32>, memref<2359296xf32>, memref<1505280xf32>, memref<3072xf32>, index, index, index) -> ()
    func.call @tensor_op_65(%s738, %s739, %c1505280) {kcert.stage = "s474_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials_14(%s739, %s198, %s740, %s199, %c490, %c768, %c3072) {kcert.stage = "s475_archived_gemm_splitk"} : (memref<1505280xf32>, memref<2359296xf32>, memref<376320xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @layernorm_row_2(%s740, %s194, %s195, %s741, %c490) {kcert.stage = "s476_archived_layernorm_row"} : (memref<376320xf32>, memref<768xf32>, memref<768xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_64(%s737, %s741, %s744, %c376320) {kcert.stage = "s478_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @zeros_2(%s745, %c768) {kcert.stage = "s479_archived_misc"} : (memref<768xf32>, index) -> ()
    func.call @cat_2(%s203, %s745, %s204, %s746, %c2304) {kcert.stage = "s480_archived_cat"} : (memref<768xf32>, memref<768xf32>, memref<768xf32>, memref<2304xf32>, index) -> ()
    func.call @split_partials_11(%s744, %s208, %s747, %s746, %c490, %c2304, %c768) {kcert.stage = "s481_archived_gemm_splitk"} : (memref<376320xf32>, memref<1769472xf32>, memref<1128960xf32>, memref<2304xf32>, index, index, index) -> ()
    func.call @reduce_2(%sv_s747_0, %s748, %c1) {kcert.stage = "s482_archived_reduce"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_52(%s748, %s749, %c11760) {kcert.stage = "s483_archived_elementwise"} : (memref<11760xf32>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_53(%sv_s747_0, %s749, %s750, %c376320) {kcert.stage = "s484_archived_elementwise"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, memref<376320xf32>, index) -> ()
    func.call @reduce_2(%sv_s747_768, %s751, %c1) {kcert.stage = "s485_archived_reduce"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_52(%s751, %s752, %c11760) {kcert.stage = "s486_archived_elementwise"} : (memref<11760xf32>, memref<11760xf32>, index) -> ()
    func.call @tensor_op_53(%sv_s747_768, %s752, %s753, %c376320) {kcert.stage = "s487_archived_elementwise"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<11760xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_54(%s750, %s754, %c376320) {kcert.stage = "s488_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_55(%s753, %s755, %c376320) {kcert.stage = "s489_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @l3_bmm_11(%s754, %s755, %s756, %c11760, %c49, %c32) {kcert.stage = "s490_archived_bmm_lanes"} : (memref<376320xf32>, memref<376320xf32>, memref<576240xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s757, %s758, %c1) {kcert.stage = "s491_archived_elementwise"} : (memref<1xf32>, memref<1xf32>, index) -> ()
    func.call @tensor_op_56(%s202, %s758, %s759, %c24) {kcert.stage = "s492_archived_elementwise"} : (memref<24xf32>, memref<1xf32>, memref<24xf32>, index) -> ()
    func.call @tensor_op_57(%s759, %s760, %c24) {kcert.stage = "s493_archived_elementwise"} : (memref<24xf32>, memref<24xf32>, index) -> ()
    func.call @tensor_op_58(%s756, %s760, %s761, %c576240) {kcert.stage = "s494_archived_elementwise"} : (memref<576240xf32>, memref<24xf32>, memref<576240xf32>, index) -> ()
    func.call @l3_addmm(%s248, %s205, %s762, %s206, %c169, %c512, %c2) {kcert.stage = "s495_archived_gemm_tiles"} : (memref<338xf32>, memref<1024xf32>, memref<86528xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @l3_bmm_12(%s762, %s207, %s763, %c169, %c24, %c512) {kcert.stage = "s497_archived_bmm_lanes"} : (memref<86528xf32>, memref<12288xf32>, memref<4056xf32>, index, index, index) -> ()
    func.call @index_rows_2(%s763, %s249, %s764, %c2401) {kcert.stage = "s498_archived_misc"} : (memref<4056xf32>, memref<2401xi64>, memref<57624xf32>, index) -> ()
    func.call @tensor_op_59(%s764, %s766, %c57624) {kcert.stage = "s499_archived_elementwise"} : (memref<57624xf32>, memref<57624xf32>, index) -> ()
    func.call @tensor_op_60(%s766, %s767, %c57624) {kcert.stage = "s501_archived_elementwise"} : (memref<57624xf32>, memref<57624xf32>, index) -> ()
    func.call @tensor_op_61(%s761, %s767, %s768, %c576240) {kcert.stage = "s502_archived_elementwise"} : (memref<576240xf32>, memref<57624xf32>, memref<576240xf32>, index) -> ()
    func.call @softmax_row_0(%s768, %s769, %c11760) {kcert.stage = "s503_archived_softmax_row"} : (memref<576240xf32>, memref<576240xf32>, index) -> ()
    func.call @tensor_op_62(%sv_s747_1536, %s770, %c376320) {kcert.stage = "s505_archived_elementwise"} : (memref<1127424xf32, strided<[1], offset: ?>>, memref<376320xf32>, index) -> ()
    func.call @l3_bmm_13(%s769, %s770, %s771, %c11760, %c32, %c49) {kcert.stage = "s506_archived_bmm_lanes"} : (memref<576240xf32>, memref<376320xf32>, memref<376320xf32>, index, index, index) -> ()
    func.call @tensor_op_63(%s771, %s772, %c376320) {kcert.stage = "s507_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @split_partials_12(%s772, %s209, %s773, %s210, %c490, %c768, %c768) {kcert.stage = "s508_archived_gemm_splitk"} : (memref<376320xf32>, memref<589824xf32>, memref<376320xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @layernorm_row_2(%s773, %s200, %s201, %s774, %c490) {kcert.stage = "s509_archived_layernorm_row"} : (memref<376320xf32>, memref<768xf32>, memref<768xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_64(%s744, %s774, %s777, %c376320) {kcert.stage = "s511_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @split_partials_13(%s777, %s213, %s778, %s214, %c490, %c3072, %c768) {kcert.stage = "s512_archived_gemm_splitk"} : (memref<376320xf32>, memref<2359296xf32>, memref<1505280xf32>, memref<3072xf32>, index, index, index) -> ()
    func.call @tensor_op_65(%s778, %s779, %c1505280) {kcert.stage = "s513_archived_elementwise"} : (memref<1505280xf32>, memref<1505280xf32>, index) -> ()
    func.call @split_partials_14(%s779, %s215, %s780, %s216, %c490, %c768, %c3072) {kcert.stage = "s514_archived_gemm_splitk"} : (memref<1505280xf32>, memref<2359296xf32>, memref<376320xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @layernorm_row_2(%s780, %s211, %s212, %s781, %c490) {kcert.stage = "s515_archived_layernorm_row"} : (memref<376320xf32>, memref<768xf32>, memref<768xf32>, memref<376320xf32>, index) -> ()
    func.call @tensor_op_64(%s777, %s781, %s784, %c376320) {kcert.stage = "s517_archived_elementwise"} : (memref<376320xf32>, memref<376320xf32>, memref<376320xf32>, index) -> ()
    func.call @layernorm_row_2(%s784, %s217, %s218, %s785, %c490) {kcert.stage = "s518_archived_layernorm_row"} : (memref<376320xf32>, memref<768xf32>, memref<768xf32>, memref<376320xf32>, index) -> ()
    func.call @reduce_3(%s785, %s788, %c1) {kcert.stage = "s520_archived_reduce"} : (memref<376320xf32>, memref<7680xf32>, index) -> ()
    func.call @gemm_warp(%s788, %s219, %s220, %s789, %c10) {kcert.stage = "s521_archived_gemm_warp"} : (memref<7680xf32>, memref<768000xf32>, memref<1000xf32>, memref<10000xf32>, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<1505280xf32>, %output: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3136 = arith.constant 3136 : index
    %c48 = arith.constant 48 : index
    %c56 = arith.constant 56 : index
    %c16 = arith.constant 16 : index
    %c4 = arith.constant 4 : index
    %c150528 = arith.constant 150528 : index
    %c50176 = arith.constant 50176 : index
    %c224 = arith.constant 224 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c48 : index
      %bp = arith.divui %i, %c48 : index
      %b = arith.divui %bp, %c3136 : index
      %p = arith.remui %bp, %c3136 : index
      %oh = arith.divui %p, %c56 : index
      %ow = arith.remui %p, %c56 : index
      %icl = arith.divui %k, %c16 : index
      %tap = arith.remui %k, %c16 : index
      %kh = arith.divui %tap, %c4 : index
      %kw = arith.remui %tap, %c4 : index
      %so_h = arith.muli %oh, %c4 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c4 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c150528 : index
      %chan = arith.muli %icl, %c50176 : index
      %rowo = arith.muli %pc_h, %c224 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<1505280xf32>
      memref.store %xl, %output[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<1505280xf32>, %b: memref<4608xf32>, %c: memref<3010560xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 48 : index
    %n = arith.constant 96 : index
    %pb = arith.constant 48 : index
    %rb = arith.constant 31360 : index
    %sb = arith.constant 48 : index
    %sa = arith.constant 48 : index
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
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<4608xf32>
          %ahb = arith.bitcast %av : f32 to i32
          %ahm = arith.andi %ahb, %magnitude : i32
          %ahn = arith.cmpi ugt, %ahm, %infinity : i32
          %aha = arith.addi %ahb, %half : i32
          %ahk = arith.andi %aha, %keep : i32
          %ahs = arith.select %ahn, %canonical, %ahk : i32
          %ah = arith.bitcast %ahs : i32 to f32
          %ad = arith.subf %av, %ah : f32
          %alb = arith.bitcast %ad : f32 to i32
          %alm = arith.andi %alb, %magnitude : i32
          %aln = arith.cmpi ugt, %alm, %infinity : i32
          %ala = arith.addi %alb, %half : i32
          %alk = arith.andi %ala, %keep : i32
          %als = arith.select %aln, %canonical, %alk : i32
          %al = arith.bitcast %als : i32 to f32
          %bhb = arith.bitcast %bv : f32 to i32
          %bhm = arith.andi %bhb, %magnitude : i32
          %bhn = arith.cmpi ugt, %bhm, %infinity : i32
          %bha = arith.addi %bhb, %half : i32
          %bhk = arith.andi %bha, %keep : i32
          %bhs = arith.select %bhn, %canonical, %bhk : i32
          %bh = arith.bitcast %bhs : i32 to f32
          %bd = arith.subf %bv, %bh : f32
          %blb = arith.bitcast %bd : f32 to i32
          %blm = arith.andi %blb, %magnitude : i32
          %bln = arith.cmpi ugt, %blm, %infinity : i32
          %bla = arith.addi %blb, %half : i32
          %blk = arith.andi %bla, %keep : i32
          %bls = arith.select %bln, %canonical, %blk : i32
          %bl = arith.bitcast %bls : i32 to f32
          %t1 = math.fma %al, %bh, %carry : f32
          %t2 = math.fma %ah, %bl, %t1 : f32
          %next = math.fma %ah, %bh, %t2 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<3010560xf32>, %out: memref<3010560xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3136 = arith.constant 3136 : index
    %c96 = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c3136 : index
      %r = arith.divui %i, %c3136 : index
      %channel = arith.remui %r, %c96 : index
      %b = arith.divui %r, %c96 : index
      %bp0 = arith.muli %b, %c3136 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c96 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<3010560xf32>
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %out[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c96 = arith.constant 96 : index
    %c3136 = arith.constant 3136 : index
    %c301056 = arith.constant 301056 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c96 : index
      %a0_t2 = arith.muli %a0_c2, %c3136 : index
      %a0_q1 = arith.divui %i, %c96 : index
      %a0_c1 = arith.remui %a0_q1, %c3136 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c301056 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c301056 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<3010560xf32>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @layernorm_stats(%x: memref<3010560xf32>, %mean: memref<31360xf32>, %inverse: memref<31360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 96 : index
    %positive_zero = arith.constant 0x00000000 : f32
    %width_word = arith.constant 0x42C00000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %count step %one {
      %base = arith.muli %row, %columns : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %columns step %one iter_args(%acc = %positive_zero) -> (f32) {
          %s_index = arith.addi %base, %k : index
          %s_value = memref.load %x[%s_index] : memref<3010560xf32>
          %s_next = arith.addf %acc, %s_value : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean_word = arith.divf %sum, %width_word : f32
        %squares = scf.for %k = %zero to %columns step %one iter_args(%acc = %positive_zero) -> (f32) {
          %q_index = arith.addi %base, %k : index
          %q_value = memref.load %x[%q_index] : memref<3010560xf32>
          %q_delta = arith.subf %q_value, %mean_word : f32
          %q_square = arith.mulf %q_delta, %q_delta : f32
          %q_next = arith.addf %acc, %q_square : f32
          scf.yield %q_next : f32
        } {kcert.id = "loop0.0.1"}
        %variance = arith.divf %squares, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse_word = arith.divf %unit, %root : f32
        %slot_index = arith.addi %row, %slot : index
        memref.store %mean_word, %mean[%slot_index] : memref<31360xf32>
        memref.store %inverse_word, %inverse[%slot_index] : memref<31360xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @layernorm_apply(%x: memref<3010560xf32>, %gamma: memref<96xf32>, %beta: memref<96xf32>, %mean: memref<31360xf32>, %inverse: memref<31360xf32>, %y: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %columns : index
      %column = arith.remui %i, %columns : index
      %value = memref.load %x[%i] : memref<3010560xf32>
      %mean_word = memref.load %mean[%row] : memref<31360xf32>
      %delta = arith.subf %value, %mean_word : f32
      %inverse_word = memref.load %inverse[%row] : memref<31360xf32>
      %normalized = arith.mulf %delta, %inverse_word : f32
      %weight = memref.load %gamma[%column] : memref<96xf32>
      %scaled = arith.mulf %normalized, %weight : f32
      %bias = memref.load %beta[%column] : memref<96xf32>
      %result = arith.addf %scaled, %bias : f32
      memref.store %result, %y[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %c10 = arith.constant 10 : index
    %c96 = arith.constant 96 : index
    %c672 = arith.constant 672 : index
    %c4704 = arith.constant 4704 : index
    %c5376 = arith.constant 5376 : index
    %c37632 = arith.constant 37632 : index
    %c301056 = arith.constant 301056 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c96 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c96 : index
      %a0_c4 = arith.remui %a0_q4, %c7 : index
      %a0_t4 = arith.muli %a0_c4, %c96 : index
      %a0_q3 = arith.divui %i, %c672 : index
      %a0_c3 = arith.remui %a0_q3, %c7 : index
      %a0_t3 = arith.muli %a0_c3, %c5376 : index
      %a0_q2 = arith.divui %i, %c4704 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c672 : index
      %a0_q1 = arith.divui %i, %c37632 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c37632 : index
      %a0_q0 = arith.divui %i, %c301056 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c301056 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<3010560xf32>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @zeros(%output: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd0 = arith.addi %i, %zero : index
      %v = arith.constant 0x00000000 : f32
      memref.store %v, %output[%i] : memref<96xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<96xf32>, %in_1: memref<96xf32>, %in_2: memref<96xf32>, %output: memref<288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c288 = arith.constant 288 : index
    %c1 = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c192 = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c288 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c288 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c96 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c96 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<96xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c96 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c96 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<96xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c96 : index
      %cb2 = arith.muli %lc2, %c1 : index
      %qb2 = arith.muli %q, %c96 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<96xf32>
      %lt1 = arith.cmpi ult, %c, %c192 : index
      %v1 = arith.select %lt1, %x1, %x2 : f32
      %lt0 = arith.cmpi ult, %c, %c96 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<3010560xf32>, %b: memref<27648xf32>, %c: memref<9031680xf32>, %bias: memref<288xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 288 : index
    %pb = arith.constant 96 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<3010560xf32>
          %bv = memref.load %b[%b_index] : memref<27648xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<288xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<9031680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce(%input: memref<9031488xf32, strided<[1], offset: ?>>, %output: memref<94080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 94080 : index
    %lanes = arith.constant 32 : index
    %sk = arith.constant 1 : index
    %k49 = arith.constant 49 : index
    %k288 = arith.constant 288 : index
    %k3 = arith.constant 3 : index
    %k32 = arith.constant 32 : index
    %k147 = arith.constant 147 : index
    %k14112 = arith.constant 14112 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_c2 = arith.remui %position, %k49 : index
        %p_t2 = arith.muli %p_c2, %k288 : index
        %p_q1 = arith.divui %position, %k49 : index
        %p_c1 = arith.remui %p_q1, %k3 : index
        %p_t1 = arith.muli %p_c1, %k32 : index
        %p_q0 = arith.divui %position, %k147 : index
        %p_t0 = arith.muli %p_q0, %k14112 : index
        %p_s0 = arith.addi %p_t2, %p_t1 : index
        %p_s1 = arith.addi %p_s0, %p_t0 : index
        %p_addr = arith.addi %p_s1, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<9031488xf32, strided<[1], offset: ?>>
          %square = arith.mulf %loaded, %loaded : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %root, %output[%out_index] : memref<94080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<94080xf32>, %buf1: memref<94080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fmin = arith.constant 0x2B8CBCCC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<94080xf32>
      %m_p = arith.cmpf ole, %x0, %fmin : f32
      %r = arith.select %m_p, %fmin, %x0 : f32
      memref.store %r, %buf1[%i] : memref<94080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<9031488xf32, strided<[1], offset: ?>>, %buf1: memref<94080xf32>, %buf2: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c96 = arith.constant 96 : index
    %c147 = arith.constant 147 : index
    %c288 = arith.constant 288 : index
    %c640 = arith.constant 640 : index
    %c4704 = arith.constant 4704 : index
    %c14112 = arith.constant 14112 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c32 : index
      %a0_q1 = arith.divui %i, %c96 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c288 : index
      %a0_q0 = arith.divui %i, %c4704 : index
      %a0_c0 = arith.remui %a0_q0, %c640 : index
      %a0_t0 = arith.muli %a0_c0, %c14112 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<9031488xf32, strided<[1], offset: ?>>
      %a1_q2 = arith.divui %i, %c32 : index
      %a1_c2 = arith.remui %a1_q2, %c3 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c96 : index
      %a1_c1 = arith.remui %a1_q1, %c49 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %a1_q0 = arith.divui %i, %c4704 : index
      %a1_c0 = arith.remui %a1_q0, %c640 : index
      %a1_t0 = arith.muli %a1_c0, %c147 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<94080xf32>
      %r = arith.divf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c96 = arith.constant 96 : index
    %c640 = arith.constant 640 : index
    %c1568 = arith.constant 1568 : index
    %c4704 = arith.constant 4704 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c96 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c3 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c4704 : index
      %a0_c0 = arith.remui %a0_q0, %c640 : index
      %a0_t0 = arith.muli %a0_c0, %c4704 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<3010560xf32>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c96 = arith.constant 96 : index
    %c640 = arith.constant 640 : index
    %c1568 = arith.constant 1568 : index
    %c4704 = arith.constant 4704 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c49 : index
      %a0_t3 = arith.muli %a0_c3, %c96 : index
      %a0_q2 = arith.divui %i, %c49 : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c3 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c4704 : index
      %a0_c0 = arith.remui %a0_q0, %c640 : index
      %a0_t0 = arith.muli %a0_c0, %c4704 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<3010560xf32>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<3010560xf32>, %b: memref<3010560xf32>, %c: memref<4609920xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 49 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<3010560xf32>
          %bv = memref.load %b[%b_index] : memref<3010560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4609920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<1xf32>, %buf1: memref<1xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1xf32>
      %r = math.log %x0 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<1xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<3xf32>, %buf1: memref<1xf32>, %buf2: memref<3xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<3xf32>
      %a1_idx = arith.addi %zero, %zero : index
      %x1 = memref.load %buf1[%a1_idx] : memref<1xf32>
      %c_p = arith.cmpf ole, %x1, %x0 : f32
      %r = arith.select %c_p, %x1, %x0 : f32
      memref.store %r, %buf2[%i] : memref<3xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<3xf32>, %buf1: memref<3xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<3xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<3xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_8(%buf0: memref<4609920xf32>, %buf1: memref<3xf32>, %buf2: memref<4609920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4609920xf32>
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c3 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %x1 = memref.load %buf1[%a1_t1] : memref<3xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<4609920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<338xf32>, %b: memref<1024xf32>, %c: memref<86528xf32>, %bias: memref<512xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 2 : index
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<338xf32>
          %bv = memref.load %b[%b_index] : memref<1024xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<512xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<86528xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_bmm_0(%a: memref<86528xf32>, %b: memref<1536xf32>, %c: memref<507xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 3 : index
    %pb = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<86528xf32>
          %bv = memref.load %b[%b_index] : memref<1536xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<507xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @index_rows(%table: memref<507xf32>, %idx: memref<2401xi64>, %output: memref<7203xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 3 : index
    %rows = arith.constant 169 : index
    %t64 = arith.constant 169 : i64
    %z64 = arith.constant 0 : i64
    %initial = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %j0 = memref.load %idx[%outer] : memref<2401xi64>
      %neg = arith.cmpi slt, %j0, %z64 : i64
      %jt = arith.addi %j0, %t64 : i64
      %j = arith.select %neg, %jt, %j0 : i64
      %out_base = arith.muli %outer, %columns : index
      scf.for %position = %zero to %columns step %one {
        %v = scf.for %lane = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %lane64 = arith.index_castui %lane : index to i64
          %hit = arith.cmpi eq, %j, %lane64 : i64
          %row = arith.muli %lane, %columns : index
          %address = arith.addi %row, %position : index
          %x = memref.load %table[%address] : memref<507xf32>
          %next = arith.select %hit, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %v, %output[%out_index] : memref<7203xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_9(%buf0: memref<7203xf32>, %buf1: memref<7203xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c49 = arith.constant 49 : index
    %c147 = arith.constant 147 : index
    %c2401 = arith.constant 2401 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    %k0_f1 = arith.constant 0x3F800000 : f32
    %k0_fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c3 : index
      %a0_q1 = arith.divui %i, %c49 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c147 : index
      %a0_q0 = arith.divui %i, %c2401 : index
      %a0_c0 = arith.remui %a0_q0, %c3 : index
      %a0_t0 = arith.muli %a0_c0, %c1 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<7203xf32>
      %t0_s_n = arith.cmpf ogt, %k0_f0, %x0 : f32
      %t0_s_m = arith.mulf %x0, %k0_fm1 : f32
      %t0_s_t = arith.select %t0_s_n, %x0, %t0_s_m : f32
      %t0_s_e = math.exp %t0_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t0_s_d = arith.addf %k0_f1, %t0_s_e : f32
      %t0_s_u = arith.select %t0_s_n, %t0_s_e, %k0_f1 : f32
      %tail0 = arith.divf %t0_s_u, %t0_s_d : f32
      memref.store %tail0, %buf1[%i] : memref<7203xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_10(%buf0: memref<7203xf32>, %buf1: memref<7203xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x41800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<7203xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<7203xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_11(%buf0: memref<4609920xf32>, %buf1: memref<7203xf32>, %buf2: memref<4609920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c49 = arith.constant 49 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4609920xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c49 : index
      %a1_c2 = arith.remui %a1_q2, %c49 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c3 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<7203xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<4609920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_partial(%x: memref<4609920xf32>, %pm: memref<658560xf32>, %ps: memref<658560xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %steps = arith.constant 1 : index
    %columns = arith.constant 49 : index
    %packets = arith.constant 7 : index
    %lanes = arith.constant 7 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %lane4 = arith.constant 4 : index
    %lane5 = arith.constant 5 : index
    %lane6 = arith.constant 6 : index
    %row_pitch = arith.constant 49 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %m, %s = scf.for %step = %zero to %steps step %one iter_args(%a = %negative_infinity, %b = %positive_zero) -> (f32, f32) {
          %offset = arith.muli %step, %columns : index
          %step_base = arith.addi %base, %offset : index
          %index0 = arith.addi %step_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %index4 = arith.addi %index0, %lane4 : index
          %index5 = arith.addi %index0, %lane5 : index
          %index6 = arith.addi %index0, %lane6 : index
          %v0 = memref.load %x[%index0] : memref<4609920xf32>
          %v1 = memref.load %x[%index1] : memref<4609920xf32>
          %v2 = memref.load %x[%index2] : memref<4609920xf32>
          %v3 = memref.load %x[%index3] : memref<4609920xf32>
          %v4 = memref.load %x[%index4] : memref<4609920xf32>
          %v5 = memref.load %x[%index5] : memref<4609920xf32>
          %v6 = memref.load %x[%index6] : memref<4609920xf32>
          %gt0 = arith.cmpf ogt, %v0, %a : f32
          %un0 = arith.cmpf uno, %v0, %v0 : f32
          %or0 = arith.select %gt0, %v0, %a : f32
          %mx0 = arith.select %un0, %v0, %or0 : f32
          %gt1 = arith.cmpf ogt, %v1, %mx0 : f32
          %un1 = arith.cmpf uno, %v1, %v1 : f32
          %or1 = arith.select %gt1, %v1, %mx0 : f32
          %mx1 = arith.select %un1, %v1, %or1 : f32
          %gt2 = arith.cmpf ogt, %v2, %mx1 : f32
          %un2 = arith.cmpf uno, %v2, %v2 : f32
          %or2 = arith.select %gt2, %v2, %mx1 : f32
          %mx2 = arith.select %un2, %v2, %or2 : f32
          %gt3 = arith.cmpf ogt, %v3, %mx2 : f32
          %un3 = arith.cmpf uno, %v3, %v3 : f32
          %or3 = arith.select %gt3, %v3, %mx2 : f32
          %mx3 = arith.select %un3, %v3, %or3 : f32
          %gt4 = arith.cmpf ogt, %v4, %mx3 : f32
          %un4 = arith.cmpf uno, %v4, %v4 : f32
          %or4 = arith.select %gt4, %v4, %mx3 : f32
          %mx4 = arith.select %un4, %v4, %or4 : f32
          %gt5 = arith.cmpf ogt, %v5, %mx4 : f32
          %un5 = arith.cmpf uno, %v5, %v5 : f32
          %or5 = arith.select %gt5, %v5, %mx4 : f32
          %mx5 = arith.select %un5, %v5, %or5 : f32
          %gt6 = arith.cmpf ogt, %v6, %mx5 : f32
          %un6 = arith.cmpf uno, %v6, %v6 : f32
          %or6 = arith.select %gt6, %v6, %mx5 : f32
          %a_next = arith.select %un6, %v6, %or6 : f32
          %same = arith.cmpf ole, %a_next, %a : f32
          %rescale_argument = arith.subf %a, %a_next : f32
          %rescale_exp = math.exp %rescale_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %rescale = arith.select %same, %unit, %rescale_exp : f32
          %r = arith.mulf %b, %rescale : f32
          %lowest0 = arith.cmpf ole, %v0, %negative_infinity : f32
          %d0 = arith.subf %v0, %a_next : f32
          %e0 = math.exp %d0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t0 = arith.select %lowest0, %positive_zero, %e0 : f32
          %r0 = arith.addf %r, %t0 : f32
          %lowest1 = arith.cmpf ole, %v1, %negative_infinity : f32
          %d1 = arith.subf %v1, %a_next : f32
          %e1 = math.exp %d1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t1 = arith.select %lowest1, %positive_zero, %e1 : f32
          %r1 = arith.addf %r0, %t1 : f32
          %lowest2 = arith.cmpf ole, %v2, %negative_infinity : f32
          %d2 = arith.subf %v2, %a_next : f32
          %e2 = math.exp %d2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t2 = arith.select %lowest2, %positive_zero, %e2 : f32
          %r2 = arith.addf %r1, %t2 : f32
          %lowest3 = arith.cmpf ole, %v3, %negative_infinity : f32
          %d3 = arith.subf %v3, %a_next : f32
          %e3 = math.exp %d3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t3 = arith.select %lowest3, %positive_zero, %e3 : f32
          %r3 = arith.addf %r2, %t3 : f32
          %lowest4 = arith.cmpf ole, %v4, %negative_infinity : f32
          %d4 = arith.subf %v4, %a_next : f32
          %e4 = math.exp %d4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t4 = arith.select %lowest4, %positive_zero, %e4 : f32
          %r4 = arith.addf %r3, %t4 : f32
          %lowest5 = arith.cmpf ole, %v5, %negative_infinity : f32
          %d5 = arith.subf %v5, %a_next : f32
          %e5 = math.exp %d5 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t5 = arith.select %lowest5, %positive_zero, %e5 : f32
          %r5 = arith.addf %r4, %t5 : f32
          %lowest6 = arith.cmpf ole, %v6, %negative_infinity : f32
          %d6 = arith.subf %v6, %a_next : f32
          %e6 = math.exp %d6 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t6 = arith.select %lowest6, %positive_zero, %e6 : f32
          %b_next = arith.addf %r5, %t6 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %m, %pm[%out_index] : memref<658560xf32>
        memref.store %s, %ps[%out_index] : memref<658560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_combine(%pm: memref<658560xf32>, %ps: memref<658560xf32>, %maximum: memref<94080xf32>, %total: memref<94080xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 7 : index
    %row_pitch = arith.constant 7 : index
    %initial_max = arith.constant 0xFF800000 : f32
    %initial_sum = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      scf.for %column = %zero to %one step %one {
        %folded_max = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_max) -> (f32) {
          %index = arith.addi %base, %fold : index
          %value = memref.load %pm[%index] : memref<658560xf32>
            %gt = arith.cmpf ogt, %value, %acc : f32
            %un = arith.cmpf uno, %value, %value : f32
            %or = arith.select %gt, %value, %acc : f32
            %next = arith.select %un, %value, %or : f32
          scf.yield %next : f32
        } {kcert.id = "loop0.0.0"}
        %gtb = arith.cmpf ogt, %folded_max, %initial_max : f32
        %unb = arith.cmpf uno, %folded_max, %folded_max : f32
        %orb = arith.select %gtb, %folded_max, %initial_max : f32
        %shift = arith.select %unb, %folded_max, %orb : f32
        %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_sum) -> (f32) {
          %index = arith.addi %base, %fold : index
          %partial_max = memref.load %pm[%index] : memref<658560xf32>
          %partial_sum = memref.load %ps[%index] : memref<658560xf32>
          %difference = arith.subf %partial_max, %shift : f32
          %scale = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %term = arith.mulf %partial_sum, %scale : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "loop0.0.1"}
        %sum = arith.addf %initial_sum, %folded : f32
        %out_index = arith.addi %row, %column : index
        memref.store %shift, %maximum[%out_index] : memref<94080xf32>
        memref.store %sum, %total[%out_index] : memref<94080xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_apply(%x: memref<4609920xf32>, %maximum: memref<94080xf32>, %total: memref<94080xf32>, %y: memref<4609920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %len = arith.constant 49 : index
    %fone = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %len : index
      %max = memref.load %maximum[%row] : memref<94080xf32>
      %sum = memref.load %total[%row] : memref<94080xf32>
      %xv = memref.load %x[%i] : memref<4609920xf32>
      %d = arith.subf %xv, %max : f32
      %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %inverse = arith.divf %fone, %sum : f32
      %q = arith.mulf %e, %inverse : f32
      memref.store %q, %y[%i] : memref<4609920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_12(%buf0: memref<9031488xf32, strided<[1], offset: ?>>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c288 = arith.constant 288 : index
    %c640 = arith.constant 640 : index
    %c1568 = arith.constant 1568 : index
    %c4704 = arith.constant 4704 : index
    %c14112 = arith.constant 14112 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c288 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c3 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c4704 : index
      %a0_c0 = arith.remui %a0_q0, %c640 : index
      %a0_t0 = arith.muli %a0_c0, %c14112 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<9031488xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_1(%a: memref<4609920xf32>, %b: memref<3010560xf32>, %c: memref<3010560xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 49 : index
    %n = arith.constant 32 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<4609920xf32>
          %bv = memref.load %b[%b_index] : memref<3010560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_13(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c96 = arith.constant 96 : index
    %c640 = arith.constant 640 : index
    %c1568 = arith.constant 1568 : index
    %c4704 = arith.constant 4704 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c1568 : index
      %a0_q1 = arith.divui %i, %c96 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c4704 : index
      %a0_c0 = arith.remui %a0_q0, %c640 : index
      %a0_t0 = arith.muli %a0_c0, %c4704 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<3010560xf32>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm_0(%a: memref<3010560xf32>, %b: memref<9216xf32>, %c: memref<3010560xf32>, %bias: memref<96xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 96 : index
    %pb = arith.constant 96 : index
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
          %bv = memref.load %b[%b_index] : memref<9216xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<96xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_14(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %c10 = arith.constant 10 : index
    %c96 = arith.constant 96 : index
    %c672 = arith.constant 672 : index
    %c4704 = arith.constant 4704 : index
    %c5376 = arith.constant 5376 : index
    %c37632 = arith.constant 37632 : index
    %c301056 = arith.constant 301056 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c96 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c96 : index
      %a0_c4 = arith.remui %a0_q4, %c7 : index
      %a0_t4 = arith.muli %a0_c4, %c96 : index
      %a0_q3 = arith.divui %i, %c672 : index
      %a0_c3 = arith.remui %a0_q3, %c8 : index
      %a0_t3 = arith.muli %a0_c3, %c4704 : index
      %a0_q2 = arith.divui %i, %c5376 : index
      %a0_c2 = arith.remui %a0_q2, %c7 : index
      %a0_t2 = arith.muli %a0_c2, %c672 : index
      %a0_q1 = arith.divui %i, %c37632 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c37632 : index
      %a0_q0 = arith.divui %i, %c301056 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c301056 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<3010560xf32>
      memref.store %x0, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @layernorm_row(%x: memref<3010560xf32>, %gamma: memref<96xf32>, %beta: memref<96xf32>, %y: memref<3010560xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 96 : index
    %steps = arith.constant 3 : index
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
    %width_word = arith.constant 0x42C00000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<3010560xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<3010560xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<3010560xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<3010560xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<3010560xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<3010560xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<3010560xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<3010560xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<3010560xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<3010560xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<3010560xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<3010560xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<3010560xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<3010560xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<3010560xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<3010560xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<3010560xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<3010560xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<3010560xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<3010560xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<3010560xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<3010560xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<3010560xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<3010560xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<3010560xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<3010560xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<3010560xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<3010560xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<3010560xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<3010560xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<3010560xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<3010560xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<3010560xf32>
          %sdelta31 = arith.subf %svalue31, %anchor : f32
          %snext31 = arith.addf %scarry31, %sdelta31 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15, %snext16, %snext17, %snext18, %snext19, %snext20, %snext21, %snext22, %snext23, %snext24, %snext25, %snext26, %snext27, %snext28, %snext29, %snext30, %snext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult16 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult17 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult18 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult19 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult20 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult21 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult22 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult23 : f32
        %sumtree0_8 = arith.addf %sresult8, %sresult24 : f32
        %sumtree0_9 = arith.addf %sresult9, %sresult25 : f32
        %sumtree0_10 = arith.addf %sresult10, %sresult26 : f32
        %sumtree0_11 = arith.addf %sresult11, %sresult27 : f32
        %sumtree0_12 = arith.addf %sresult12, %sresult28 : f32
        %sumtree0_13 = arith.addf %sresult13, %sresult29 : f32
        %sumtree0_14 = arith.addf %sresult14, %sresult30 : f32
        %sumtree0_15 = arith.addf %sresult15, %sresult31 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_8 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_9 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_10 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_11 : f32
        %sumtree1_4 = arith.addf %sumtree0_4, %sumtree0_12 : f32
        %sumtree1_5 = arith.addf %sumtree0_5, %sumtree0_13 : f32
        %sumtree1_6 = arith.addf %sumtree0_6, %sumtree0_14 : f32
        %sumtree1_7 = arith.addf %sumtree0_7, %sumtree0_15 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_4 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_5 : f32
        %sumtree2_2 = arith.addf %sumtree1_2, %sumtree1_6 : f32
        %sumtree2_3 = arith.addf %sumtree1_3, %sumtree1_7 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_2 : f32
        %sumtree3_1 = arith.addf %sumtree2_1, %sumtree2_3 : f32
        %sumtree4_0 = arith.addf %sumtree3_0, %sumtree3_1 : f32
        %mean_delta = arith.divf %sumtree4_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<3010560xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<3010560xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<3010560xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<3010560xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<3010560xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<3010560xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<3010560xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<3010560xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<3010560xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<3010560xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<3010560xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<3010560xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<3010560xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<3010560xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<3010560xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<3010560xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<3010560xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<3010560xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<3010560xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<3010560xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<3010560xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<3010560xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<3010560xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<3010560xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<3010560xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<3010560xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<3010560xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<3010560xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<3010560xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<3010560xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<3010560xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<3010560xf32>
          %qdelta31 = arith.subf %qvalue31, %mean : f32
          %qsquare31 = arith.mulf %qdelta31, %qdelta31 : f32
          %qnext31 = arith.addf %qcarry31, %qsquare31 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15, %qnext16, %qnext17, %qnext18, %qnext19, %qnext20, %qnext21, %qnext22, %qnext23, %qnext24, %qnext25, %qnext26, %qnext27, %qnext28, %qnext29, %qnext30, %qnext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult16 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult17 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult18 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult19 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult20 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult21 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult22 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult23 : f32
        %sqtree0_8 = arith.addf %qresult8, %qresult24 : f32
        %sqtree0_9 = arith.addf %qresult9, %qresult25 : f32
        %sqtree0_10 = arith.addf %qresult10, %qresult26 : f32
        %sqtree0_11 = arith.addf %qresult11, %qresult27 : f32
        %sqtree0_12 = arith.addf %qresult12, %qresult28 : f32
        %sqtree0_13 = arith.addf %qresult13, %qresult29 : f32
        %sqtree0_14 = arith.addf %qresult14, %qresult30 : f32
        %sqtree0_15 = arith.addf %qresult15, %qresult31 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_8 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_9 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_10 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_11 : f32
        %sqtree1_4 = arith.addf %sqtree0_4, %sqtree0_12 : f32
        %sqtree1_5 = arith.addf %sqtree0_5, %sqtree0_13 : f32
        %sqtree1_6 = arith.addf %sqtree0_6, %sqtree0_14 : f32
        %sqtree1_7 = arith.addf %sqtree0_7, %sqtree0_15 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_4 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_5 : f32
        %sqtree2_2 = arith.addf %sqtree1_2, %sqtree1_6 : f32
        %sqtree2_3 = arith.addf %sqtree1_3, %sqtree1_7 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_2 : f32
        %sqtree3_1 = arith.addf %sqtree2_1, %sqtree2_3 : f32
        %sqtree4_0 = arith.addf %sqtree3_0, %sqtree3_1 : f32
        %variance = arith.divf %sqtree4_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<3010560xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<96xf32>
        %bias = memref.load %beta[%column] : memref<96xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<3010560xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tensor_op_15(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %buf2: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<3010560xf32>
      %x1 = memref.load %buf1[%i] : memref<3010560xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<3010560xf32>, %b: memref<36864xf32>, %c: memref<12042240xf32>, %bias: memref<384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 96 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<3010560xf32>
          %bv = memref.load %b[%b_index] : memref<36864xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<384xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<12042240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_16(%buf0: memref<12042240xf32>, %buf1: memref<12042240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fs = arith.constant 0x3F3504F3 : f32
    %fh = arith.constant 0x3F000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<12042240xf32>
      %g_z = arith.mulf %x0, %fs : f32
      %g_e = math.erf %g_z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %g_h = arith.mulf %x0, %fh : f32
      %g_w = arith.addf %f1, %g_e : f32
      %r = arith.mulf %g_h, %g_w : f32
      memref.store %r, %buf1[%i] : memref<12042240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<12042240xf32>, %b: memref<36864xf32>, %c: memref<6021120xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 96 : index
    %pb = arith.constant 384 : index
    %rb = arith.constant 31360 : index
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
          %av = memref.load %a[%a_index] : memref<12042240xf32>
          %bv = memref.load %b[%b_index] : memref<36864xf32>
          %ahb = arith.bitcast %av : f32 to i32
          %ahm = arith.andi %ahb, %magnitude : i32
          %ahn = arith.cmpi ugt, %ahm, %infinity : i32
          %aha = arith.addi %ahb, %half : i32
          %ahk = arith.andi %aha, %keep : i32
          %ahs = arith.select %ahn, %canonical, %ahk : i32
          %ah = arith.bitcast %ahs : i32 to f32
          %ad = arith.subf %av, %ah : f32
          %alb = arith.bitcast %ad : f32 to i32
          %alm = arith.andi %alb, %magnitude : i32
          %aln = arith.cmpi ugt, %alm, %infinity : i32
          %ala = arith.addi %alb, %half : i32
          %alk = arith.andi %ala, %keep : i32
          %als = arith.select %aln, %canonical, %alk : i32
          %al = arith.bitcast %als : i32 to f32
          %bhb = arith.bitcast %bv : f32 to i32
          %bhm = arith.andi %bhb, %magnitude : i32
          %bhn = arith.cmpi ugt, %bhm, %infinity : i32
          %bha = arith.addi %bhb, %half : i32
          %bhk = arith.andi %bha, %keep : i32
          %bhs = arith.select %bhn, %canonical, %bhk : i32
          %bh = arith.bitcast %bhs : i32 to f32
          %bd = arith.subf %bv, %bh : f32
          %blb = arith.bitcast %bd : f32 to i32
          %blm = arith.andi %blb, %magnitude : i32
          %bln = arith.cmpi ugt, %blm, %infinity : i32
          %bla = arith.addi %blb, %half : i32
          %blk = arith.andi %bla, %keep : i32
          %bls = arith.select %bln, %canonical, %blk : i32
          %bl = arith.bitcast %bls : i32 to f32
          %t1 = math.fma %al, %bh, %carry : f32
          %t2 = math.fma %ah, %bl, %t1 : f32
          %next = math.fma %ah, %bh, %t2 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<6021120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<6021120xf32>, %out: memref<3010560xf32>, %bias: memref<96xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 96 : index
    %slice_pitch = arith.constant 3010560 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<6021120xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<96xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @roll(%in0: memref<3010560xf32>, %output: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c56 = arith.constant 56 : index
    %c5376 = arith.constant 5376 : index
    %c301056 = arith.constant 301056 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c96 : index
      %q2 = arith.divui %i, %c96 : index
      %crd2 = arith.remui %q2, %c56 : index
      %q1 = arith.divui %i, %c5376 : index
      %crd1 = arith.remui %q1, %c56 : index
      %q0 = arith.divui %i, %c301056 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c301056 : index
      %s0_1 = arith.addi %crd1, %c3 : index
      %w0_1 = arith.remui %s0_1, %c56 : index
      %m0_1 = arith.muli %w0_1, %c5376 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c3 : index
      %w0_2 = arith.remui %s0_2, %c56 : index
      %m0_2 = arith.muli %w0_2, %c96 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %m0_3 = arith.muli %crd3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<3010560xf32>
      memref.store %x0, %output[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_17(%buf0: memref<4609920xf32>, %buf1: memref<153664xf32>, %buf2: memref<4609920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c64 = arith.constant 64 : index
    %c2401 = arith.constant 2401 : index
    %c7203 = arith.constant 7203 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4609920xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c49 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q3 = arith.divui %i, %c49 : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c49 : index
      %a1_q1 = arith.divui %i, %c7203 : index
      %a1_c1 = arith.remui %a1_q1, %c64 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<153664xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<4609920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @roll_0(%in0: memref<3010560xf32>, %output: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c56 = arith.constant 56 : index
    %c5376 = arith.constant 5376 : index
    %c301056 = arith.constant 301056 : index
    %c53 = arith.constant 53 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c96 : index
      %q2 = arith.divui %i, %c96 : index
      %crd2 = arith.remui %q2, %c56 : index
      %q1 = arith.divui %i, %c5376 : index
      %crd1 = arith.remui %q1, %c56 : index
      %q0 = arith.divui %i, %c301056 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c301056 : index
      %s0_1 = arith.addi %crd1, %c53 : index
      %w0_1 = arith.remui %s0_1, %c56 : index
      %m0_1 = arith.muli %w0_1, %c5376 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c53 : index
      %w0_2 = arith.remui %s0_2, %c56 : index
      %m0_2 = arith.muli %w0_2, %c96 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %m0_3 = arith.muli %crd3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<3010560xf32>
      memref.store %x0, %output[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_strided(%in0: memref<3005088xf32, strided<[1], offset: ?>>, %in1: memref<3005088xf32, strided<[1], offset: ?>>, %in2: memref<3005088xf32, strided<[1], offset: ?>>, %in3: memref<3005088xf32, strided<[1], offset: ?>>, %output: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c28 = arith.constant 28 : index
    %c10752 = arith.constant 10752 : index
    %c301056 = arith.constant 301056 : index
    %c192 = arith.constant 192 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c384 : index
      %q2 = arith.divui %i, %c384 : index
      %crd2 = arith.remui %q2, %c28 : index
      %q1 = arith.divui %i, %c10752 : index
      %crd1 = arith.remui %q1, %c28 : index
      %q0 = arith.divui %i, %c301056 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c301056 : index
      %m0_1 = arith.muli %crd1, %c10752 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %m0_2 = arith.muli %crd2, %c192 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %s0_3 = arith.addi %crd3, %zero : index
      %w0_3 = arith.remui %s0_3, %c96 : index
      %m0_3 = arith.muli %w0_3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<3005088xf32, strided<[1], offset: ?>>
      %m1_0 = arith.muli %crd0, %c301056 : index
      %m1_1 = arith.muli %crd1, %c10752 : index
      %a1_1 = arith.addi %m1_0, %m1_1 : index
      %m1_2 = arith.muli %crd2, %c192 : index
      %a1_2 = arith.addi %a1_1, %m1_2 : index
      %s1_3 = arith.addi %crd3, %zero : index
      %w1_3 = arith.remui %s1_3, %c96 : index
      %m1_3 = arith.muli %w1_3, %c1 : index
      %a1_3 = arith.addi %a1_2, %m1_3 : index
      %x1 = memref.load %in1[%a1_3] : memref<3005088xf32, strided<[1], offset: ?>>
      %m2_0 = arith.muli %crd0, %c301056 : index
      %m2_1 = arith.muli %crd1, %c10752 : index
      %a2_1 = arith.addi %m2_0, %m2_1 : index
      %m2_2 = arith.muli %crd2, %c192 : index
      %a2_2 = arith.addi %a2_1, %m2_2 : index
      %s2_3 = arith.addi %crd3, %zero : index
      %w2_3 = arith.remui %s2_3, %c96 : index
      %m2_3 = arith.muli %w2_3, %c1 : index
      %a2_3 = arith.addi %a2_2, %m2_3 : index
      %x2 = memref.load %in2[%a2_3] : memref<3005088xf32, strided<[1], offset: ?>>
      %m3_0 = arith.muli %crd0, %c301056 : index
      %m3_1 = arith.muli %crd1, %c10752 : index
      %a3_1 = arith.addi %m3_0, %m3_1 : index
      %m3_2 = arith.muli %crd2, %c192 : index
      %a3_2 = arith.addi %a3_1, %m3_2 : index
      %s3_3 = arith.addi %crd3, %zero : index
      %w3_3 = arith.remui %s3_3, %c96 : index
      %m3_3 = arith.muli %w3_3, %c1 : index
      %a3_3 = arith.addi %a3_2, %m3_3 : index
      %x3 = memref.load %in3[%a3_3] : memref<3005088xf32, strided<[1], offset: ?>>
      %hi0 = arith.constant 96 : index
      %hi1 = arith.constant 192 : index
      %hi2 = arith.constant 288 : index
      %lt2 = arith.cmpi ult, %crd3, %hi2 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %crd3, %hi1 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %crd3, %hi0 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_2(%a: memref<3010560xf32>, %b: memref<73728xf32>, %c: memref<1505280xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 384 : index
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
          %bv = memref.load %b[%b_index] : memref<73728xf32>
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

  func.func @layernorm_row_0(%x: memref<1505280xf32>, %gamma: memref<192xf32>, %beta: memref<192xf32>, %y: memref<1505280xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 192 : index
    %steps = arith.constant 6 : index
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
    %width_word = arith.constant 0x43400000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<1505280xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<1505280xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<1505280xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<1505280xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<1505280xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<1505280xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<1505280xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<1505280xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<1505280xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<1505280xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<1505280xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<1505280xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<1505280xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<1505280xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<1505280xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<1505280xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<1505280xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<1505280xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<1505280xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<1505280xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<1505280xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<1505280xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<1505280xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<1505280xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<1505280xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<1505280xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<1505280xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<1505280xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<1505280xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<1505280xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<1505280xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<1505280xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<1505280xf32>
          %sdelta31 = arith.subf %svalue31, %anchor : f32
          %snext31 = arith.addf %scarry31, %sdelta31 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15, %snext16, %snext17, %snext18, %snext19, %snext20, %snext21, %snext22, %snext23, %snext24, %snext25, %snext26, %snext27, %snext28, %snext29, %snext30, %snext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult16 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult17 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult18 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult19 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult20 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult21 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult22 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult23 : f32
        %sumtree0_8 = arith.addf %sresult8, %sresult24 : f32
        %sumtree0_9 = arith.addf %sresult9, %sresult25 : f32
        %sumtree0_10 = arith.addf %sresult10, %sresult26 : f32
        %sumtree0_11 = arith.addf %sresult11, %sresult27 : f32
        %sumtree0_12 = arith.addf %sresult12, %sresult28 : f32
        %sumtree0_13 = arith.addf %sresult13, %sresult29 : f32
        %sumtree0_14 = arith.addf %sresult14, %sresult30 : f32
        %sumtree0_15 = arith.addf %sresult15, %sresult31 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_8 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_9 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_10 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_11 : f32
        %sumtree1_4 = arith.addf %sumtree0_4, %sumtree0_12 : f32
        %sumtree1_5 = arith.addf %sumtree0_5, %sumtree0_13 : f32
        %sumtree1_6 = arith.addf %sumtree0_6, %sumtree0_14 : f32
        %sumtree1_7 = arith.addf %sumtree0_7, %sumtree0_15 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_4 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_5 : f32
        %sumtree2_2 = arith.addf %sumtree1_2, %sumtree1_6 : f32
        %sumtree2_3 = arith.addf %sumtree1_3, %sumtree1_7 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_2 : f32
        %sumtree3_1 = arith.addf %sumtree2_1, %sumtree2_3 : f32
        %sumtree4_0 = arith.addf %sumtree3_0, %sumtree3_1 : f32
        %mean_delta = arith.divf %sumtree4_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<1505280xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<1505280xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<1505280xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<1505280xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<1505280xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<1505280xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<1505280xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<1505280xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<1505280xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<1505280xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<1505280xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<1505280xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<1505280xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<1505280xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<1505280xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<1505280xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<1505280xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<1505280xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<1505280xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<1505280xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<1505280xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<1505280xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<1505280xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<1505280xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<1505280xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<1505280xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<1505280xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<1505280xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<1505280xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<1505280xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<1505280xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<1505280xf32>
          %qdelta31 = arith.subf %qvalue31, %mean : f32
          %qsquare31 = arith.mulf %qdelta31, %qdelta31 : f32
          %qnext31 = arith.addf %qcarry31, %qsquare31 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15, %qnext16, %qnext17, %qnext18, %qnext19, %qnext20, %qnext21, %qnext22, %qnext23, %qnext24, %qnext25, %qnext26, %qnext27, %qnext28, %qnext29, %qnext30, %qnext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult16 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult17 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult18 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult19 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult20 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult21 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult22 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult23 : f32
        %sqtree0_8 = arith.addf %qresult8, %qresult24 : f32
        %sqtree0_9 = arith.addf %qresult9, %qresult25 : f32
        %sqtree0_10 = arith.addf %qresult10, %qresult26 : f32
        %sqtree0_11 = arith.addf %qresult11, %qresult27 : f32
        %sqtree0_12 = arith.addf %qresult12, %qresult28 : f32
        %sqtree0_13 = arith.addf %qresult13, %qresult29 : f32
        %sqtree0_14 = arith.addf %qresult14, %qresult30 : f32
        %sqtree0_15 = arith.addf %qresult15, %qresult31 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_8 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_9 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_10 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_11 : f32
        %sqtree1_4 = arith.addf %sqtree0_4, %sqtree0_12 : f32
        %sqtree1_5 = arith.addf %sqtree0_5, %sqtree0_13 : f32
        %sqtree1_6 = arith.addf %sqtree0_6, %sqtree0_14 : f32
        %sqtree1_7 = arith.addf %sqtree0_7, %sqtree0_15 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_4 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_5 : f32
        %sqtree2_2 = arith.addf %sqtree1_2, %sqtree1_6 : f32
        %sqtree2_3 = arith.addf %sqtree1_3, %sqtree1_7 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_2 : f32
        %sqtree3_1 = arith.addf %sqtree2_1, %sqtree2_3 : f32
        %sqtree4_0 = arith.addf %sqtree3_0, %sqtree3_1 : f32
        %variance = arith.divf %sqtree4_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<1505280xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<192xf32>
        %bias = memref.load %beta[%column] : memref<192xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<1505280xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tensor_op_18(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c192 = arith.constant 192 : index
    %c1344 = arith.constant 1344 : index
    %c5376 = arith.constant 5376 : index
    %c9408 = arith.constant 9408 : index
    %c37632 = arith.constant 37632 : index
    %c150528 = arith.constant 150528 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c192 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c192 : index
      %a0_c4 = arith.remui %a0_q4, %c7 : index
      %a0_t4 = arith.muli %a0_c4, %c192 : index
      %a0_q3 = arith.divui %i, %c1344 : index
      %a0_c3 = arith.remui %a0_q3, %c7 : index
      %a0_t3 = arith.muli %a0_c3, %c5376 : index
      %a0_q2 = arith.divui %i, %c9408 : index
      %a0_c2 = arith.remui %a0_q2, %c4 : index
      %a0_t2 = arith.muli %a0_c2, %c1344 : index
      %a0_q1 = arith.divui %i, %c37632 : index
      %a0_c1 = arith.remui %a0_q1, %c4 : index
      %a0_t1 = arith.muli %a0_c1, %c37632 : index
      %a0_q0 = arith.divui %i, %c150528 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c150528 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<1505280xf32>
      memref.store %x0, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @zeros_0(%output: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd0 = arith.addi %i, %zero : index
      %v = arith.constant 0x00000000 : f32
      memref.store %v, %output[%i] : memref<192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_0(%in_0: memref<192xf32>, %in_1: memref<192xf32>, %in_2: memref<192xf32>, %output: memref<576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c576 = arith.constant 576 : index
    %c1 = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c576 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c576 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c192 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c192 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<192xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c192 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c192 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<192xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c192 : index
      %cb2 = arith.muli %lc2, %c1 : index
      %qb2 = arith.muli %q, %c192 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<192xf32>
      %lt1 = arith.cmpi ult, %c, %c384 : index
      %v1 = arith.select %lt1, %x1, %x2 : f32
      %lt0 = arith.cmpi ult, %c, %c192 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<1505280xf32>, %b: memref<110592xf32>, %c: memref<4515840xf32>, %bias: memref<576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 576 : index
    %pb = arith.constant 192 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<110592xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<576xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<4515840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_0(%input: memref<4515456xf32, strided<[1], offset: ?>>, %output: memref<47040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 47040 : index
    %lanes = arith.constant 32 : index
    %sk = arith.constant 1 : index
    %k49 = arith.constant 49 : index
    %k576 = arith.constant 576 : index
    %k6 = arith.constant 6 : index
    %k32 = arith.constant 32 : index
    %k294 = arith.constant 294 : index
    %k28224 = arith.constant 28224 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_c2 = arith.remui %position, %k49 : index
        %p_t2 = arith.muli %p_c2, %k576 : index
        %p_q1 = arith.divui %position, %k49 : index
        %p_c1 = arith.remui %p_q1, %k6 : index
        %p_t1 = arith.muli %p_c1, %k32 : index
        %p_q0 = arith.divui %position, %k294 : index
        %p_t0 = arith.muli %p_q0, %k28224 : index
        %p_s0 = arith.addi %p_t2, %p_t1 : index
        %p_s1 = arith.addi %p_s0, %p_t0 : index
        %p_addr = arith.addi %p_s1, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<4515456xf32, strided<[1], offset: ?>>
          %square = arith.mulf %loaded, %loaded : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %root, %output[%out_index] : memref<47040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_19(%buf0: memref<47040xf32>, %buf1: memref<47040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fmin = arith.constant 0x2B8CBCCC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<47040xf32>
      %m_p = arith.cmpf ole, %x0, %fmin : f32
      %r = arith.select %m_p, %fmin, %x0 : f32
      memref.store %r, %buf1[%i] : memref<47040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_20(%buf0: memref<4515456xf32, strided<[1], offset: ?>>, %buf1: memref<47040xf32>, %buf2: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c160 = arith.constant 160 : index
    %c192 = arith.constant 192 : index
    %c294 = arith.constant 294 : index
    %c576 = arith.constant 576 : index
    %c9408 = arith.constant 9408 : index
    %c28224 = arith.constant 28224 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c6 : index
      %a0_t2 = arith.muli %a0_c2, %c32 : index
      %a0_q1 = arith.divui %i, %c192 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c576 : index
      %a0_q0 = arith.divui %i, %c9408 : index
      %a0_c0 = arith.remui %a0_q0, %c160 : index
      %a0_t0 = arith.muli %a0_c0, %c28224 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<4515456xf32, strided<[1], offset: ?>>
      %a1_q2 = arith.divui %i, %c32 : index
      %a1_c2 = arith.remui %a1_q2, %c6 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c192 : index
      %a1_c1 = arith.remui %a1_q1, %c49 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %a1_q0 = arith.divui %i, %c9408 : index
      %a1_c0 = arith.remui %a1_q0, %c160 : index
      %a1_t0 = arith.muli %a1_c0, %c294 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<47040xf32>
      %r = arith.divf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_21(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c160 = arith.constant 160 : index
    %c192 = arith.constant 192 : index
    %c1568 = arith.constant 1568 : index
    %c9408 = arith.constant 9408 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c192 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c6 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c9408 : index
      %a0_c0 = arith.remui %a0_q0, %c160 : index
      %a0_t0 = arith.muli %a0_c0, %c9408 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<1505280xf32>
      memref.store %x0, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_22(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c160 = arith.constant 160 : index
    %c192 = arith.constant 192 : index
    %c1568 = arith.constant 1568 : index
    %c9408 = arith.constant 9408 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c49 : index
      %a0_t3 = arith.muli %a0_c3, %c192 : index
      %a0_q2 = arith.divui %i, %c49 : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c6 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c9408 : index
      %a0_c0 = arith.remui %a0_q0, %c160 : index
      %a0_t0 = arith.muli %a0_c0, %c9408 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<1505280xf32>
      memref.store %x0, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_3(%a: memref<1505280xf32>, %b: memref<1505280xf32>, %c: memref<2304960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 49 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<1505280xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2304960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_23(%buf0: memref<6xf32>, %buf1: memref<1xf32>, %buf2: memref<6xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<6xf32>
      %a1_idx = arith.addi %zero, %zero : index
      %x1 = memref.load %buf1[%a1_idx] : memref<1xf32>
      %c_p = arith.cmpf ole, %x1, %x0 : f32
      %r = arith.select %c_p, %x1, %x0 : f32
      memref.store %r, %buf2[%i] : memref<6xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_24(%buf0: memref<6xf32>, %buf1: memref<6xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<6xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<6xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_25(%buf0: memref<2304960xf32>, %buf1: memref<6xf32>, %buf2: memref<2304960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2304960xf32>
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c6 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %x1 = memref.load %buf1[%a1_t1] : memref<6xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<2304960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_4(%a: memref<86528xf32>, %b: memref<3072xf32>, %c: memref<1014xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 6 : index
    %pb = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<86528xf32>
          %bv = memref.load %b[%b_index] : memref<3072xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1014xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @index_rows_0(%table: memref<1014xf32>, %idx: memref<2401xi64>, %output: memref<14406xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 6 : index
    %rows = arith.constant 169 : index
    %t64 = arith.constant 169 : i64
    %z64 = arith.constant 0 : i64
    %initial = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %j0 = memref.load %idx[%outer] : memref<2401xi64>
      %neg = arith.cmpi slt, %j0, %z64 : i64
      %jt = arith.addi %j0, %t64 : i64
      %j = arith.select %neg, %jt, %j0 : i64
      %out_base = arith.muli %outer, %columns : index
      scf.for %position = %zero to %columns step %one {
        %v = scf.for %lane = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %lane64 = arith.index_castui %lane : index to i64
          %hit = arith.cmpi eq, %j, %lane64 : i64
          %row = arith.muli %lane, %columns : index
          %address = arith.addi %row, %position : index
          %x = memref.load %table[%address] : memref<1014xf32>
          %next = arith.select %hit, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %v, %output[%out_index] : memref<14406xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_26(%buf0: memref<14406xf32>, %buf1: memref<14406xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c49 = arith.constant 49 : index
    %c294 = arith.constant 294 : index
    %c2401 = arith.constant 2401 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    %k0_f1 = arith.constant 0x3F800000 : f32
    %k0_fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c6 : index
      %a0_q1 = arith.divui %i, %c49 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c294 : index
      %a0_q0 = arith.divui %i, %c2401 : index
      %a0_c0 = arith.remui %a0_q0, %c6 : index
      %a0_t0 = arith.muli %a0_c0, %c1 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<14406xf32>
      %t0_s_n = arith.cmpf ogt, %k0_f0, %x0 : f32
      %t0_s_m = arith.mulf %x0, %k0_fm1 : f32
      %t0_s_t = arith.select %t0_s_n, %x0, %t0_s_m : f32
      %t0_s_e = math.exp %t0_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t0_s_d = arith.addf %k0_f1, %t0_s_e : f32
      %t0_s_u = arith.select %t0_s_n, %t0_s_e, %k0_f1 : f32
      %tail0 = arith.divf %t0_s_u, %t0_s_d : f32
      memref.store %tail0, %buf1[%i] : memref<14406xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_27(%buf0: memref<14406xf32>, %buf1: memref<14406xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x41800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<14406xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<14406xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_28(%buf0: memref<2304960xf32>, %buf1: memref<14406xf32>, %buf2: memref<2304960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c49 = arith.constant 49 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2304960xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c49 : index
      %a1_c2 = arith.remui %a1_q2, %c49 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c6 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<14406xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<2304960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_partial_0(%x: memref<2304960xf32>, %pm: memref<329280xf32>, %ps: memref<329280xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %steps = arith.constant 1 : index
    %columns = arith.constant 49 : index
    %packets = arith.constant 7 : index
    %lanes = arith.constant 7 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %lane4 = arith.constant 4 : index
    %lane5 = arith.constant 5 : index
    %lane6 = arith.constant 6 : index
    %row_pitch = arith.constant 49 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %m, %s = scf.for %step = %zero to %steps step %one iter_args(%a = %negative_infinity, %b = %positive_zero) -> (f32, f32) {
          %offset = arith.muli %step, %columns : index
          %step_base = arith.addi %base, %offset : index
          %index0 = arith.addi %step_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %index4 = arith.addi %index0, %lane4 : index
          %index5 = arith.addi %index0, %lane5 : index
          %index6 = arith.addi %index0, %lane6 : index
          %v0 = memref.load %x[%index0] : memref<2304960xf32>
          %v1 = memref.load %x[%index1] : memref<2304960xf32>
          %v2 = memref.load %x[%index2] : memref<2304960xf32>
          %v3 = memref.load %x[%index3] : memref<2304960xf32>
          %v4 = memref.load %x[%index4] : memref<2304960xf32>
          %v5 = memref.load %x[%index5] : memref<2304960xf32>
          %v6 = memref.load %x[%index6] : memref<2304960xf32>
          %gt0 = arith.cmpf ogt, %v0, %a : f32
          %un0 = arith.cmpf uno, %v0, %v0 : f32
          %or0 = arith.select %gt0, %v0, %a : f32
          %mx0 = arith.select %un0, %v0, %or0 : f32
          %gt1 = arith.cmpf ogt, %v1, %mx0 : f32
          %un1 = arith.cmpf uno, %v1, %v1 : f32
          %or1 = arith.select %gt1, %v1, %mx0 : f32
          %mx1 = arith.select %un1, %v1, %or1 : f32
          %gt2 = arith.cmpf ogt, %v2, %mx1 : f32
          %un2 = arith.cmpf uno, %v2, %v2 : f32
          %or2 = arith.select %gt2, %v2, %mx1 : f32
          %mx2 = arith.select %un2, %v2, %or2 : f32
          %gt3 = arith.cmpf ogt, %v3, %mx2 : f32
          %un3 = arith.cmpf uno, %v3, %v3 : f32
          %or3 = arith.select %gt3, %v3, %mx2 : f32
          %mx3 = arith.select %un3, %v3, %or3 : f32
          %gt4 = arith.cmpf ogt, %v4, %mx3 : f32
          %un4 = arith.cmpf uno, %v4, %v4 : f32
          %or4 = arith.select %gt4, %v4, %mx3 : f32
          %mx4 = arith.select %un4, %v4, %or4 : f32
          %gt5 = arith.cmpf ogt, %v5, %mx4 : f32
          %un5 = arith.cmpf uno, %v5, %v5 : f32
          %or5 = arith.select %gt5, %v5, %mx4 : f32
          %mx5 = arith.select %un5, %v5, %or5 : f32
          %gt6 = arith.cmpf ogt, %v6, %mx5 : f32
          %un6 = arith.cmpf uno, %v6, %v6 : f32
          %or6 = arith.select %gt6, %v6, %mx5 : f32
          %a_next = arith.select %un6, %v6, %or6 : f32
          %same = arith.cmpf ole, %a_next, %a : f32
          %rescale_argument = arith.subf %a, %a_next : f32
          %rescale_exp = math.exp %rescale_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %rescale = arith.select %same, %unit, %rescale_exp : f32
          %r = arith.mulf %b, %rescale : f32
          %lowest0 = arith.cmpf ole, %v0, %negative_infinity : f32
          %d0 = arith.subf %v0, %a_next : f32
          %e0 = math.exp %d0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t0 = arith.select %lowest0, %positive_zero, %e0 : f32
          %r0 = arith.addf %r, %t0 : f32
          %lowest1 = arith.cmpf ole, %v1, %negative_infinity : f32
          %d1 = arith.subf %v1, %a_next : f32
          %e1 = math.exp %d1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t1 = arith.select %lowest1, %positive_zero, %e1 : f32
          %r1 = arith.addf %r0, %t1 : f32
          %lowest2 = arith.cmpf ole, %v2, %negative_infinity : f32
          %d2 = arith.subf %v2, %a_next : f32
          %e2 = math.exp %d2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t2 = arith.select %lowest2, %positive_zero, %e2 : f32
          %r2 = arith.addf %r1, %t2 : f32
          %lowest3 = arith.cmpf ole, %v3, %negative_infinity : f32
          %d3 = arith.subf %v3, %a_next : f32
          %e3 = math.exp %d3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t3 = arith.select %lowest3, %positive_zero, %e3 : f32
          %r3 = arith.addf %r2, %t3 : f32
          %lowest4 = arith.cmpf ole, %v4, %negative_infinity : f32
          %d4 = arith.subf %v4, %a_next : f32
          %e4 = math.exp %d4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t4 = arith.select %lowest4, %positive_zero, %e4 : f32
          %r4 = arith.addf %r3, %t4 : f32
          %lowest5 = arith.cmpf ole, %v5, %negative_infinity : f32
          %d5 = arith.subf %v5, %a_next : f32
          %e5 = math.exp %d5 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t5 = arith.select %lowest5, %positive_zero, %e5 : f32
          %r5 = arith.addf %r4, %t5 : f32
          %lowest6 = arith.cmpf ole, %v6, %negative_infinity : f32
          %d6 = arith.subf %v6, %a_next : f32
          %e6 = math.exp %d6 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t6 = arith.select %lowest6, %positive_zero, %e6 : f32
          %b_next = arith.addf %r5, %t6 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %m, %pm[%out_index] : memref<329280xf32>
        memref.store %s, %ps[%out_index] : memref<329280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_combine_0(%pm: memref<329280xf32>, %ps: memref<329280xf32>, %maximum: memref<47040xf32>, %total: memref<47040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 7 : index
    %row_pitch = arith.constant 7 : index
    %initial_max = arith.constant 0xFF800000 : f32
    %initial_sum = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      scf.for %column = %zero to %one step %one {
        %folded_max = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_max) -> (f32) {
          %index = arith.addi %base, %fold : index
          %value = memref.load %pm[%index] : memref<329280xf32>
            %gt = arith.cmpf ogt, %value, %acc : f32
            %un = arith.cmpf uno, %value, %value : f32
            %or = arith.select %gt, %value, %acc : f32
            %next = arith.select %un, %value, %or : f32
          scf.yield %next : f32
        } {kcert.id = "loop0.0.0"}
        %gtb = arith.cmpf ogt, %folded_max, %initial_max : f32
        %unb = arith.cmpf uno, %folded_max, %folded_max : f32
        %orb = arith.select %gtb, %folded_max, %initial_max : f32
        %shift = arith.select %unb, %folded_max, %orb : f32
        %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_sum) -> (f32) {
          %index = arith.addi %base, %fold : index
          %partial_max = memref.load %pm[%index] : memref<329280xf32>
          %partial_sum = memref.load %ps[%index] : memref<329280xf32>
          %difference = arith.subf %partial_max, %shift : f32
          %scale = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %term = arith.mulf %partial_sum, %scale : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "loop0.0.1"}
        %sum = arith.addf %initial_sum, %folded : f32
        %out_index = arith.addi %row, %column : index
        memref.store %shift, %maximum[%out_index] : memref<47040xf32>
        memref.store %sum, %total[%out_index] : memref<47040xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_apply_0(%x: memref<2304960xf32>, %maximum: memref<47040xf32>, %total: memref<47040xf32>, %y: memref<2304960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %len = arith.constant 49 : index
    %fone = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %len : index
      %max = memref.load %maximum[%row] : memref<47040xf32>
      %sum = memref.load %total[%row] : memref<47040xf32>
      %xv = memref.load %x[%i] : memref<2304960xf32>
      %d = arith.subf %xv, %max : f32
      %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %inverse = arith.divf %fone, %sum : f32
      %q = arith.mulf %e, %inverse : f32
      memref.store %q, %y[%i] : memref<2304960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_29(%buf0: memref<4515456xf32, strided<[1], offset: ?>>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c160 = arith.constant 160 : index
    %c576 = arith.constant 576 : index
    %c1568 = arith.constant 1568 : index
    %c9408 = arith.constant 9408 : index
    %c28224 = arith.constant 28224 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c576 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c6 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c9408 : index
      %a0_c0 = arith.remui %a0_q0, %c160 : index
      %a0_t0 = arith.muli %a0_c0, %c28224 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<4515456xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_5(%a: memref<2304960xf32>, %b: memref<1505280xf32>, %c: memref<1505280xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 49 : index
    %n = arith.constant 32 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<2304960xf32>
          %bv = memref.load %b[%b_index] : memref<1505280xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_30(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c160 = arith.constant 160 : index
    %c192 = arith.constant 192 : index
    %c1568 = arith.constant 1568 : index
    %c9408 = arith.constant 9408 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c6 : index
      %a0_t2 = arith.muli %a0_c2, %c1568 : index
      %a0_q1 = arith.divui %i, %c192 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c9408 : index
      %a0_c0 = arith.remui %a0_q0, %c160 : index
      %a0_t0 = arith.muli %a0_c0, %c9408 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<1505280xf32>
      memref.store %x0, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_4(%a: memref<1505280xf32>, %b: memref<36864xf32>, %c: memref<1505280xf32>, %bias: memref<192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 192 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<36864xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<192xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_31(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c192 = arith.constant 192 : index
    %c1344 = arith.constant 1344 : index
    %c5376 = arith.constant 5376 : index
    %c9408 = arith.constant 9408 : index
    %c37632 = arith.constant 37632 : index
    %c150528 = arith.constant 150528 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c192 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c192 : index
      %a0_c4 = arith.remui %a0_q4, %c7 : index
      %a0_t4 = arith.muli %a0_c4, %c192 : index
      %a0_q3 = arith.divui %i, %c1344 : index
      %a0_c3 = arith.remui %a0_q3, %c4 : index
      %a0_t3 = arith.muli %a0_c3, %c9408 : index
      %a0_q2 = arith.divui %i, %c5376 : index
      %a0_c2 = arith.remui %a0_q2, %c7 : index
      %a0_t2 = arith.muli %a0_c2, %c1344 : index
      %a0_q1 = arith.divui %i, %c37632 : index
      %a0_c1 = arith.remui %a0_q1, %c4 : index
      %a0_t1 = arith.muli %a0_c1, %c37632 : index
      %a0_q0 = arith.divui %i, %c150528 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c150528 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<1505280xf32>
      memref.store %x0, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_32(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %buf2: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1505280xf32>
      %x1 = memref.load %buf1[%i] : memref<1505280xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<1505280xf32>, %b: memref<147456xf32>, %c: memref<6021120xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 192 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 192 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<147456xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<6021120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_33(%buf0: memref<6021120xf32>, %buf1: memref<6021120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fs = arith.constant 0x3F3504F3 : f32
    %fh = arith.constant 0x3F000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<6021120xf32>
      %g_z = arith.mulf %x0, %fs : f32
      %g_e = math.erf %g_z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %g_h = arith.mulf %x0, %fh : f32
      %g_w = arith.addf %f1, %g_e : f32
      %r = arith.mulf %g_h, %g_w : f32
      memref.store %r, %buf1[%i] : memref<6021120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_6(%a: memref<6021120xf32>, %b: memref<147456xf32>, %c: memref<1505280xf32>, %bias: memref<192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<6021120xf32>
          %bv = memref.load %b[%b_index] : memref<147456xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<192xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @roll_1(%in0: memref<1505280xf32>, %output: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c28 = arith.constant 28 : index
    %c5376 = arith.constant 5376 : index
    %c150528 = arith.constant 150528 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c192 : index
      %q2 = arith.divui %i, %c192 : index
      %crd2 = arith.remui %q2, %c28 : index
      %q1 = arith.divui %i, %c5376 : index
      %crd1 = arith.remui %q1, %c28 : index
      %q0 = arith.divui %i, %c150528 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c150528 : index
      %s0_1 = arith.addi %crd1, %c3 : index
      %w0_1 = arith.remui %s0_1, %c28 : index
      %m0_1 = arith.muli %w0_1, %c5376 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c3 : index
      %w0_2 = arith.remui %s0_2, %c28 : index
      %m0_2 = arith.muli %w0_2, %c192 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %m0_3 = arith.muli %crd3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<1505280xf32>
      memref.store %x0, %output[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_34(%buf0: memref<2304960xf32>, %buf1: memref<38416xf32>, %buf2: memref<2304960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c49 = arith.constant 49 : index
    %c2401 = arith.constant 2401 : index
    %c14406 = arith.constant 14406 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2304960xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c49 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q3 = arith.divui %i, %c49 : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c49 : index
      %a1_q1 = arith.divui %i, %c14406 : index
      %a1_c1 = arith.remui %a1_q1, %c16 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<38416xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<2304960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @roll_2(%in0: memref<1505280xf32>, %output: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c28 = arith.constant 28 : index
    %c5376 = arith.constant 5376 : index
    %c150528 = arith.constant 150528 : index
    %c25 = arith.constant 25 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c192 : index
      %q2 = arith.divui %i, %c192 : index
      %crd2 = arith.remui %q2, %c28 : index
      %q1 = arith.divui %i, %c5376 : index
      %crd1 = arith.remui %q1, %c28 : index
      %q0 = arith.divui %i, %c150528 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c150528 : index
      %s0_1 = arith.addi %crd1, %c25 : index
      %w0_1 = arith.remui %s0_1, %c28 : index
      %m0_1 = arith.muli %w0_1, %c5376 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c25 : index
      %w0_2 = arith.remui %s0_2, %c28 : index
      %m0_2 = arith.muli %w0_2, %c192 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %m0_3 = arith.muli %crd3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<1505280xf32>
      memref.store %x0, %output[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_strided_0(%in0: memref<1499712xf32, strided<[1], offset: ?>>, %in1: memref<1499712xf32, strided<[1], offset: ?>>, %in2: memref<1499712xf32, strided<[1], offset: ?>>, %in3: memref<1499712xf32, strided<[1], offset: ?>>, %output: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c768 = arith.constant 768 : index
    %c14 = arith.constant 14 : index
    %c10752 = arith.constant 10752 : index
    %c150528 = arith.constant 150528 : index
    %c384 = arith.constant 384 : index
    %c192 = arith.constant 192 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c768 : index
      %q2 = arith.divui %i, %c768 : index
      %crd2 = arith.remui %q2, %c14 : index
      %q1 = arith.divui %i, %c10752 : index
      %crd1 = arith.remui %q1, %c14 : index
      %q0 = arith.divui %i, %c150528 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c150528 : index
      %m0_1 = arith.muli %crd1, %c10752 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %m0_2 = arith.muli %crd2, %c384 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %s0_3 = arith.addi %crd3, %zero : index
      %w0_3 = arith.remui %s0_3, %c192 : index
      %m0_3 = arith.muli %w0_3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<1499712xf32, strided<[1], offset: ?>>
      %m1_0 = arith.muli %crd0, %c150528 : index
      %m1_1 = arith.muli %crd1, %c10752 : index
      %a1_1 = arith.addi %m1_0, %m1_1 : index
      %m1_2 = arith.muli %crd2, %c384 : index
      %a1_2 = arith.addi %a1_1, %m1_2 : index
      %s1_3 = arith.addi %crd3, %zero : index
      %w1_3 = arith.remui %s1_3, %c192 : index
      %m1_3 = arith.muli %w1_3, %c1 : index
      %a1_3 = arith.addi %a1_2, %m1_3 : index
      %x1 = memref.load %in1[%a1_3] : memref<1499712xf32, strided<[1], offset: ?>>
      %m2_0 = arith.muli %crd0, %c150528 : index
      %m2_1 = arith.muli %crd1, %c10752 : index
      %a2_1 = arith.addi %m2_0, %m2_1 : index
      %m2_2 = arith.muli %crd2, %c384 : index
      %a2_2 = arith.addi %a2_1, %m2_2 : index
      %s2_3 = arith.addi %crd3, %zero : index
      %w2_3 = arith.remui %s2_3, %c192 : index
      %m2_3 = arith.muli %w2_3, %c1 : index
      %a2_3 = arith.addi %a2_2, %m2_3 : index
      %x2 = memref.load %in2[%a2_3] : memref<1499712xf32, strided<[1], offset: ?>>
      %m3_0 = arith.muli %crd0, %c150528 : index
      %m3_1 = arith.muli %crd1, %c10752 : index
      %a3_1 = arith.addi %m3_0, %m3_1 : index
      %m3_2 = arith.muli %crd2, %c384 : index
      %a3_2 = arith.addi %a3_1, %m3_2 : index
      %s3_3 = arith.addi %crd3, %zero : index
      %w3_3 = arith.remui %s3_3, %c192 : index
      %m3_3 = arith.muli %w3_3, %c1 : index
      %a3_3 = arith.addi %a3_2, %m3_3 : index
      %x3 = memref.load %in3[%a3_3] : memref<1499712xf32, strided<[1], offset: ?>>
      %hi0 = arith.constant 192 : index
      %hi1 = arith.constant 384 : index
      %hi2 = arith.constant 576 : index
      %lt2 = arith.cmpi ult, %crd3, %hi2 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %crd3, %hi1 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %crd3, %hi0 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_6(%a: memref<1505280xf32>, %b: memref<294912xf32>, %c: memref<752640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 768 : index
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
          %bv = memref.load %b[%b_index] : memref<294912xf32>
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

  func.func @layernorm_row_1(%x: memref<752640xf32>, %gamma: memref<384xf32>, %beta: memref<384xf32>, %y: memref<752640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 384 : index
    %steps = arith.constant 12 : index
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
    %width_word = arith.constant 0x43C00000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<752640xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<752640xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<752640xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<752640xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<752640xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<752640xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<752640xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<752640xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<752640xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<752640xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<752640xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<752640xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<752640xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<752640xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<752640xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<752640xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<752640xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<752640xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<752640xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<752640xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<752640xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<752640xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<752640xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<752640xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<752640xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<752640xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<752640xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<752640xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<752640xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<752640xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<752640xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<752640xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<752640xf32>
          %sdelta31 = arith.subf %svalue31, %anchor : f32
          %snext31 = arith.addf %scarry31, %sdelta31 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15, %snext16, %snext17, %snext18, %snext19, %snext20, %snext21, %snext22, %snext23, %snext24, %snext25, %snext26, %snext27, %snext28, %snext29, %snext30, %snext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult16 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult17 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult18 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult19 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult20 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult21 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult22 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult23 : f32
        %sumtree0_8 = arith.addf %sresult8, %sresult24 : f32
        %sumtree0_9 = arith.addf %sresult9, %sresult25 : f32
        %sumtree0_10 = arith.addf %sresult10, %sresult26 : f32
        %sumtree0_11 = arith.addf %sresult11, %sresult27 : f32
        %sumtree0_12 = arith.addf %sresult12, %sresult28 : f32
        %sumtree0_13 = arith.addf %sresult13, %sresult29 : f32
        %sumtree0_14 = arith.addf %sresult14, %sresult30 : f32
        %sumtree0_15 = arith.addf %sresult15, %sresult31 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_8 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_9 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_10 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_11 : f32
        %sumtree1_4 = arith.addf %sumtree0_4, %sumtree0_12 : f32
        %sumtree1_5 = arith.addf %sumtree0_5, %sumtree0_13 : f32
        %sumtree1_6 = arith.addf %sumtree0_6, %sumtree0_14 : f32
        %sumtree1_7 = arith.addf %sumtree0_7, %sumtree0_15 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_4 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_5 : f32
        %sumtree2_2 = arith.addf %sumtree1_2, %sumtree1_6 : f32
        %sumtree2_3 = arith.addf %sumtree1_3, %sumtree1_7 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_2 : f32
        %sumtree3_1 = arith.addf %sumtree2_1, %sumtree2_3 : f32
        %sumtree4_0 = arith.addf %sumtree3_0, %sumtree3_1 : f32
        %mean_delta = arith.divf %sumtree4_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<752640xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<752640xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<752640xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<752640xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<752640xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<752640xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<752640xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<752640xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<752640xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<752640xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<752640xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<752640xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<752640xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<752640xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<752640xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<752640xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<752640xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<752640xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<752640xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<752640xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<752640xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<752640xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<752640xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<752640xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<752640xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<752640xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<752640xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<752640xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<752640xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<752640xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<752640xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<752640xf32>
          %qdelta31 = arith.subf %qvalue31, %mean : f32
          %qsquare31 = arith.mulf %qdelta31, %qdelta31 : f32
          %qnext31 = arith.addf %qcarry31, %qsquare31 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15, %qnext16, %qnext17, %qnext18, %qnext19, %qnext20, %qnext21, %qnext22, %qnext23, %qnext24, %qnext25, %qnext26, %qnext27, %qnext28, %qnext29, %qnext30, %qnext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult16 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult17 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult18 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult19 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult20 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult21 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult22 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult23 : f32
        %sqtree0_8 = arith.addf %qresult8, %qresult24 : f32
        %sqtree0_9 = arith.addf %qresult9, %qresult25 : f32
        %sqtree0_10 = arith.addf %qresult10, %qresult26 : f32
        %sqtree0_11 = arith.addf %qresult11, %qresult27 : f32
        %sqtree0_12 = arith.addf %qresult12, %qresult28 : f32
        %sqtree0_13 = arith.addf %qresult13, %qresult29 : f32
        %sqtree0_14 = arith.addf %qresult14, %qresult30 : f32
        %sqtree0_15 = arith.addf %qresult15, %qresult31 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_8 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_9 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_10 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_11 : f32
        %sqtree1_4 = arith.addf %sqtree0_4, %sqtree0_12 : f32
        %sqtree1_5 = arith.addf %sqtree0_5, %sqtree0_13 : f32
        %sqtree1_6 = arith.addf %sqtree0_6, %sqtree0_14 : f32
        %sqtree1_7 = arith.addf %sqtree0_7, %sqtree0_15 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_4 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_5 : f32
        %sqtree2_2 = arith.addf %sqtree1_2, %sqtree1_6 : f32
        %sqtree2_3 = arith.addf %sqtree1_3, %sqtree1_7 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_2 : f32
        %sqtree3_1 = arith.addf %sqtree2_1, %sqtree2_3 : f32
        %sqtree4_0 = arith.addf %sqtree3_0, %sqtree3_1 : f32
        %variance = arith.divf %sqtree4_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<752640xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<384xf32>
        %bias = memref.load %beta[%column] : memref<384xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<752640xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tensor_op_35(%buf0: memref<752640xf32>, %buf1: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c384 = arith.constant 384 : index
    %c2688 = arith.constant 2688 : index
    %c5376 = arith.constant 5376 : index
    %c18816 = arith.constant 18816 : index
    %c37632 = arith.constant 37632 : index
    %c75264 = arith.constant 75264 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c384 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c384 : index
      %a0_c4 = arith.remui %a0_q4, %c7 : index
      %a0_t4 = arith.muli %a0_c4, %c384 : index
      %a0_q3 = arith.divui %i, %c2688 : index
      %a0_c3 = arith.remui %a0_q3, %c7 : index
      %a0_t3 = arith.muli %a0_c3, %c5376 : index
      %a0_q2 = arith.divui %i, %c18816 : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c2688 : index
      %a0_q1 = arith.divui %i, %c37632 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c37632 : index
      %a0_q0 = arith.divui %i, %c75264 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c75264 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<752640xf32>
      memref.store %x0, %buf1[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @zeros_1(%output: memref<384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd0 = arith.addi %i, %zero : index
      %v = arith.constant 0x00000000 : f32
      memref.store %v, %output[%i] : memref<384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_1(%in_0: memref<384xf32>, %in_1: memref<384xf32>, %in_2: memref<384xf32>, %output: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1152 = arith.constant 1152 : index
    %c1 = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c768 = arith.constant 768 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1152 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c1152 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c384 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c384 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<384xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c384 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c384 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<384xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c384 : index
      %cb2 = arith.muli %lc2, %c1 : index
      %qb2 = arith.muli %q, %c384 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<384xf32>
      %lt1 = arith.cmpi ult, %c, %c768 : index
      %v1 = arith.select %lt1, %x1, %x2 : f32
      %lt0 = arith.cmpi ult, %c, %c384 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<1152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_7(%a: memref<752640xf32>, %b: memref<442368xf32>, %c: memref<2257920xf32>, %bias: memref<1152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 1152 : index
    %pb = arith.constant 384 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<752640xf32>
          %bv = memref.load %b[%b_index] : memref<442368xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<1152xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<2257920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_1(%input: memref<2257152xf32, strided<[1], offset: ?>>, %output: memref<23520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 23520 : index
    %lanes = arith.constant 32 : index
    %sk = arith.constant 1 : index
    %k49 = arith.constant 49 : index
    %k1152 = arith.constant 1152 : index
    %k12 = arith.constant 12 : index
    %k32 = arith.constant 32 : index
    %k588 = arith.constant 588 : index
    %k56448 = arith.constant 56448 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_c2 = arith.remui %position, %k49 : index
        %p_t2 = arith.muli %p_c2, %k1152 : index
        %p_q1 = arith.divui %position, %k49 : index
        %p_c1 = arith.remui %p_q1, %k12 : index
        %p_t1 = arith.muli %p_c1, %k32 : index
        %p_q0 = arith.divui %position, %k588 : index
        %p_t0 = arith.muli %p_q0, %k56448 : index
        %p_s0 = arith.addi %p_t2, %p_t1 : index
        %p_s1 = arith.addi %p_s0, %p_t0 : index
        %p_addr = arith.addi %p_s1, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<2257152xf32, strided<[1], offset: ?>>
          %square = arith.mulf %loaded, %loaded : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %root, %output[%out_index] : memref<23520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_36(%buf0: memref<23520xf32>, %buf1: memref<23520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fmin = arith.constant 0x2B8CBCCC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<23520xf32>
      %m_p = arith.cmpf ole, %x0, %fmin : f32
      %r = arith.select %m_p, %fmin, %x0 : f32
      memref.store %r, %buf1[%i] : memref<23520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_37(%buf0: memref<2257152xf32, strided<[1], offset: ?>>, %buf1: memref<23520xf32>, %buf2: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c49 = arith.constant 49 : index
    %c384 = arith.constant 384 : index
    %c588 = arith.constant 588 : index
    %c1152 = arith.constant 1152 : index
    %c18816 = arith.constant 18816 : index
    %c56448 = arith.constant 56448 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c12 : index
      %a0_t2 = arith.muli %a0_c2, %c32 : index
      %a0_q1 = arith.divui %i, %c384 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c1152 : index
      %a0_q0 = arith.divui %i, %c18816 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c56448 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<2257152xf32, strided<[1], offset: ?>>
      %a1_q2 = arith.divui %i, %c32 : index
      %a1_c2 = arith.remui %a1_q2, %c12 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c384 : index
      %a1_c1 = arith.remui %a1_q1, %c49 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %a1_q0 = arith.divui %i, %c18816 : index
      %a1_c0 = arith.remui %a1_q0, %c40 : index
      %a1_t0 = arith.muli %a1_c0, %c588 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<23520xf32>
      %r = arith.divf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_38(%buf0: memref<752640xf32>, %buf1: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c49 = arith.constant 49 : index
    %c384 = arith.constant 384 : index
    %c1568 = arith.constant 1568 : index
    %c18816 = arith.constant 18816 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c384 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c12 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c18816 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c18816 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<752640xf32>
      memref.store %x0, %buf1[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_39(%buf0: memref<752640xf32>, %buf1: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c49 = arith.constant 49 : index
    %c384 = arith.constant 384 : index
    %c1568 = arith.constant 1568 : index
    %c18816 = arith.constant 18816 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c49 : index
      %a0_t3 = arith.muli %a0_c3, %c384 : index
      %a0_q2 = arith.divui %i, %c49 : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c12 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c18816 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c18816 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<752640xf32>
      memref.store %x0, %buf1[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_7(%a: memref<752640xf32>, %b: memref<752640xf32>, %c: memref<1152480xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 49 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<752640xf32>
          %bv = memref.load %b[%b_index] : memref<752640xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1152480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_40(%buf0: memref<12xf32>, %buf1: memref<1xf32>, %buf2: memref<12xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<12xf32>
      %a1_idx = arith.addi %zero, %zero : index
      %x1 = memref.load %buf1[%a1_idx] : memref<1xf32>
      %c_p = arith.cmpf ole, %x1, %x0 : f32
      %r = arith.select %c_p, %x1, %x0 : f32
      memref.store %r, %buf2[%i] : memref<12xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_41(%buf0: memref<12xf32>, %buf1: memref<12xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<12xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<12xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_42(%buf0: memref<1152480xf32>, %buf1: memref<12xf32>, %buf2: memref<1152480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1152480xf32>
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c12 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %x1 = memref.load %buf1[%a1_t1] : memref<12xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<1152480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_8(%a: memref<86528xf32>, %b: memref<6144xf32>, %c: memref<2028xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 12 : index
    %pb = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<86528xf32>
          %bv = memref.load %b[%b_index] : memref<6144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2028xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @index_rows_1(%table: memref<2028xf32>, %idx: memref<2401xi64>, %output: memref<28812xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 12 : index
    %rows = arith.constant 169 : index
    %t64 = arith.constant 169 : i64
    %z64 = arith.constant 0 : i64
    %initial = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %j0 = memref.load %idx[%outer] : memref<2401xi64>
      %neg = arith.cmpi slt, %j0, %z64 : i64
      %jt = arith.addi %j0, %t64 : i64
      %j = arith.select %neg, %jt, %j0 : i64
      %out_base = arith.muli %outer, %columns : index
      scf.for %position = %zero to %columns step %one {
        %v = scf.for %lane = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %lane64 = arith.index_castui %lane : index to i64
          %hit = arith.cmpi eq, %j, %lane64 : i64
          %row = arith.muli %lane, %columns : index
          %address = arith.addi %row, %position : index
          %x = memref.load %table[%address] : memref<2028xf32>
          %next = arith.select %hit, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %v, %output[%out_index] : memref<28812xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_43(%buf0: memref<28812xf32>, %buf1: memref<28812xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c49 = arith.constant 49 : index
    %c588 = arith.constant 588 : index
    %c2401 = arith.constant 2401 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    %k0_f1 = arith.constant 0x3F800000 : f32
    %k0_fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c12 : index
      %a0_q1 = arith.divui %i, %c49 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c588 : index
      %a0_q0 = arith.divui %i, %c2401 : index
      %a0_c0 = arith.remui %a0_q0, %c12 : index
      %a0_t0 = arith.muli %a0_c0, %c1 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<28812xf32>
      %t0_s_n = arith.cmpf ogt, %k0_f0, %x0 : f32
      %t0_s_m = arith.mulf %x0, %k0_fm1 : f32
      %t0_s_t = arith.select %t0_s_n, %x0, %t0_s_m : f32
      %t0_s_e = math.exp %t0_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t0_s_d = arith.addf %k0_f1, %t0_s_e : f32
      %t0_s_u = arith.select %t0_s_n, %t0_s_e, %k0_f1 : f32
      %tail0 = arith.divf %t0_s_u, %t0_s_d : f32
      memref.store %tail0, %buf1[%i] : memref<28812xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_44(%buf0: memref<28812xf32>, %buf1: memref<28812xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x41800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<28812xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<28812xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_45(%buf0: memref<1152480xf32>, %buf1: memref<28812xf32>, %buf2: memref<1152480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c49 = arith.constant 49 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1152480xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c49 : index
      %a1_c2 = arith.remui %a1_q2, %c49 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c12 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<28812xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<1152480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_stats(%x: memref<1152480xf32>, %maximum: memref<23520xf32>, %total: memref<23520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %len = arith.constant 49 : index
    %fneginf = arith.constant 0xFF800000 : f32
    %fzero = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %count step %one {
      %base = arith.muli %row, %len : index
      scf.for %slot = %zero to %one step %one {
        %max = scf.for %k = %zero to %len step %one iter_args(%acc = %fneginf) -> (f32) {
          %m_a = arith.addi %base, %k : index
          %m_v = memref.load %x[%m_a] : memref<1152480xf32>
          %m_gt = arith.cmpf ogt, %m_v, %acc : f32
          %m_nan = arith.cmpf uno, %m_v, %m_v : f32
          %m_take = arith.ori %m_gt, %m_nan : i1
          %m_next = arith.select %m_take, %m_v, %acc : f32
          scf.yield %m_next : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %k = %zero to %len step %one iter_args(%acc = %fzero) -> (f32) {
          %s_a = arith.addi %base, %k : index
          %s_v = memref.load %x[%s_a] : memref<1152480xf32>
          %s_d = arith.subf %s_v, %max : f32
          %s_e = math.exp %s_d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s_next = arith.addf %acc, %s_e : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.1"}
        %slot_index = arith.addi %row, %slot : index
        memref.store %max, %maximum[%slot_index] : memref<23520xf32>
        memref.store %sum, %total[%slot_index] : memref<23520xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_apply_1(%x: memref<1152480xf32>, %maximum: memref<23520xf32>, %total: memref<23520xf32>, %y: memref<1152480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %len = arith.constant 49 : index
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %len : index
      %max = memref.load %maximum[%row] : memref<23520xf32>
      %sum = memref.load %total[%row] : memref<23520xf32>
      %xv = memref.load %x[%i] : memref<1152480xf32>
      %d = arith.subf %xv, %max : f32
      %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %q = arith.divf %e, %sum : f32
      memref.store %q, %y[%i] : memref<1152480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_46(%buf0: memref<2257152xf32, strided<[1], offset: ?>>, %buf1: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c49 = arith.constant 49 : index
    %c1152 = arith.constant 1152 : index
    %c1568 = arith.constant 1568 : index
    %c18816 = arith.constant 18816 : index
    %c56448 = arith.constant 56448 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c1152 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c12 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c18816 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c56448 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<2257152xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_9(%a: memref<1152480xf32>, %b: memref<752640xf32>, %c: memref<752640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 49 : index
    %n = arith.constant 32 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<1152480xf32>
          %bv = memref.load %b[%b_index] : memref<752640xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_47(%buf0: memref<752640xf32>, %buf1: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c49 = arith.constant 49 : index
    %c384 = arith.constant 384 : index
    %c1568 = arith.constant 1568 : index
    %c18816 = arith.constant 18816 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c12 : index
      %a0_t2 = arith.muli %a0_c2, %c1568 : index
      %a0_q1 = arith.divui %i, %c384 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c18816 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c18816 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<752640xf32>
      memref.store %x0, %buf1[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_8(%a: memref<752640xf32>, %b: memref<147456xf32>, %c: memref<752640xf32>, %bias: memref<384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 384 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<752640xf32>
          %bv = memref.load %b[%b_index] : memref<147456xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<384xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_48(%buf0: memref<752640xf32>, %buf1: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c384 = arith.constant 384 : index
    %c2688 = arith.constant 2688 : index
    %c5376 = arith.constant 5376 : index
    %c18816 = arith.constant 18816 : index
    %c37632 = arith.constant 37632 : index
    %c75264 = arith.constant 75264 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c384 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c384 : index
      %a0_c4 = arith.remui %a0_q4, %c7 : index
      %a0_t4 = arith.muli %a0_c4, %c384 : index
      %a0_q3 = arith.divui %i, %c2688 : index
      %a0_c3 = arith.remui %a0_q3, %c2 : index
      %a0_t3 = arith.muli %a0_c3, %c18816 : index
      %a0_q2 = arith.divui %i, %c5376 : index
      %a0_c2 = arith.remui %a0_q2, %c7 : index
      %a0_t2 = arith.muli %a0_c2, %c2688 : index
      %a0_q1 = arith.divui %i, %c37632 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c37632 : index
      %a0_q0 = arith.divui %i, %c75264 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c75264 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<752640xf32>
      memref.store %x0, %buf1[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_49(%buf0: memref<752640xf32>, %buf1: memref<752640xf32>, %buf2: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<752640xf32>
      %x1 = memref.load %buf1[%i] : memref<752640xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_9(%a: memref<752640xf32>, %b: memref<589824xf32>, %c: memref<3010560xf32>, %bias: memref<1536xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 1536 : index
    %pb = arith.constant 384 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<752640xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<1536xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<3010560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_50(%buf0: memref<3010560xf32>, %buf1: memref<3010560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fs = arith.constant 0x3F3504F3 : f32
    %fh = arith.constant 0x3F000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<3010560xf32>
      %g_z = arith.mulf %x0, %fs : f32
      %g_e = math.erf %g_z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %g_h = arith.mulf %x0, %fh : f32
      %g_w = arith.addf %f1, %g_e : f32
      %r = arith.mulf %g_h, %g_w : f32
      memref.store %r, %buf1[%i] : memref<3010560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_10(%a: memref<3010560xf32>, %b: memref<589824xf32>, %c: memref<752640xf32>, %bias: memref<384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1536 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 1536 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<3010560xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<384xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<752640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @roll_3(%in0: memref<752640xf32>, %output: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c14 = arith.constant 14 : index
    %c5376 = arith.constant 5376 : index
    %c75264 = arith.constant 75264 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c384 : index
      %q2 = arith.divui %i, %c384 : index
      %crd2 = arith.remui %q2, %c14 : index
      %q1 = arith.divui %i, %c5376 : index
      %crd1 = arith.remui %q1, %c14 : index
      %q0 = arith.divui %i, %c75264 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c75264 : index
      %s0_1 = arith.addi %crd1, %c3 : index
      %w0_1 = arith.remui %s0_1, %c14 : index
      %m0_1 = arith.muli %w0_1, %c5376 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c3 : index
      %w0_2 = arith.remui %s0_2, %c14 : index
      %m0_2 = arith.muli %w0_2, %c384 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %m0_3 = arith.muli %crd3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<752640xf32>
      memref.store %x0, %output[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_51(%buf0: memref<1152480xf32>, %buf1: memref<9604xf32>, %buf2: memref<1152480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c49 = arith.constant 49 : index
    %c2401 = arith.constant 2401 : index
    %c28812 = arith.constant 28812 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1152480xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c49 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q3 = arith.divui %i, %c49 : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c49 : index
      %a1_q1 = arith.divui %i, %c28812 : index
      %a1_c1 = arith.remui %a1_q1, %c4 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<9604xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<1152480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @roll_4(%in0: memref<752640xf32>, %output: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c14 = arith.constant 14 : index
    %c5376 = arith.constant 5376 : index
    %c75264 = arith.constant 75264 : index
    %c11 = arith.constant 11 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c384 : index
      %q2 = arith.divui %i, %c384 : index
      %crd2 = arith.remui %q2, %c14 : index
      %q1 = arith.divui %i, %c5376 : index
      %crd1 = arith.remui %q1, %c14 : index
      %q0 = arith.divui %i, %c75264 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c75264 : index
      %s0_1 = arith.addi %crd1, %c11 : index
      %w0_1 = arith.remui %s0_1, %c14 : index
      %m0_1 = arith.muli %w0_1, %c5376 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c11 : index
      %w0_2 = arith.remui %s0_2, %c14 : index
      %m0_2 = arith.muli %w0_2, %c384 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %m0_3 = arith.muli %crd3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<752640xf32>
      memref.store %x0, %output[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_strided_1(%in0: memref<746880xf32, strided<[1], offset: ?>>, %in1: memref<746880xf32, strided<[1], offset: ?>>, %in2: memref<746880xf32, strided<[1], offset: ?>>, %in3: memref<746880xf32, strided<[1], offset: ?>>, %output: memref<752640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1536 = arith.constant 1536 : index
    %c7 = arith.constant 7 : index
    %c10752 = arith.constant 10752 : index
    %c75264 = arith.constant 75264 : index
    %c768 = arith.constant 768 : index
    %c384 = arith.constant 384 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd3 = arith.remui %i, %c1536 : index
      %q2 = arith.divui %i, %c1536 : index
      %crd2 = arith.remui %q2, %c7 : index
      %q1 = arith.divui %i, %c10752 : index
      %crd1 = arith.remui %q1, %c7 : index
      %q0 = arith.divui %i, %c75264 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c75264 : index
      %m0_1 = arith.muli %crd1, %c10752 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %m0_2 = arith.muli %crd2, %c768 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %s0_3 = arith.addi %crd3, %zero : index
      %w0_3 = arith.remui %s0_3, %c384 : index
      %m0_3 = arith.muli %w0_3, %c1 : index
      %a0_3 = arith.addi %a0_2, %m0_3 : index
      %x0 = memref.load %in0[%a0_3] : memref<746880xf32, strided<[1], offset: ?>>
      %m1_0 = arith.muli %crd0, %c75264 : index
      %m1_1 = arith.muli %crd1, %c10752 : index
      %a1_1 = arith.addi %m1_0, %m1_1 : index
      %m1_2 = arith.muli %crd2, %c768 : index
      %a1_2 = arith.addi %a1_1, %m1_2 : index
      %s1_3 = arith.addi %crd3, %zero : index
      %w1_3 = arith.remui %s1_3, %c384 : index
      %m1_3 = arith.muli %w1_3, %c1 : index
      %a1_3 = arith.addi %a1_2, %m1_3 : index
      %x1 = memref.load %in1[%a1_3] : memref<746880xf32, strided<[1], offset: ?>>
      %m2_0 = arith.muli %crd0, %c75264 : index
      %m2_1 = arith.muli %crd1, %c10752 : index
      %a2_1 = arith.addi %m2_0, %m2_1 : index
      %m2_2 = arith.muli %crd2, %c768 : index
      %a2_2 = arith.addi %a2_1, %m2_2 : index
      %s2_3 = arith.addi %crd3, %zero : index
      %w2_3 = arith.remui %s2_3, %c384 : index
      %m2_3 = arith.muli %w2_3, %c1 : index
      %a2_3 = arith.addi %a2_2, %m2_3 : index
      %x2 = memref.load %in2[%a2_3] : memref<746880xf32, strided<[1], offset: ?>>
      %m3_0 = arith.muli %crd0, %c75264 : index
      %m3_1 = arith.muli %crd1, %c10752 : index
      %a3_1 = arith.addi %m3_0, %m3_1 : index
      %m3_2 = arith.muli %crd2, %c768 : index
      %a3_2 = arith.addi %a3_1, %m3_2 : index
      %s3_3 = arith.addi %crd3, %zero : index
      %w3_3 = arith.remui %s3_3, %c384 : index
      %m3_3 = arith.muli %w3_3, %c1 : index
      %a3_3 = arith.addi %a3_2, %m3_3 : index
      %x3 = memref.load %in3[%a3_3] : memref<746880xf32, strided<[1], offset: ?>>
      %hi0 = arith.constant 384 : index
      %hi1 = arith.constant 768 : index
      %hi2 = arith.constant 1152 : index
      %lt2 = arith.cmpi ult, %crd3, %hi2 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %crd3, %hi1 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %crd3, %hi0 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<752640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_10(%a: memref<752640xf32>, %b: memref<1179648xf32>, %c: memref<376320xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1536 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 1536 : index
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
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @layernorm_row_2(%x: memref<376320xf32>, %gamma: memref<768xf32>, %beta: memref<768xf32>, %y: memref<376320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 768 : index
    %steps = arith.constant 24 : index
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
    %width_word = arith.constant 0x44400000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<376320xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<376320xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<376320xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<376320xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<376320xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<376320xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<376320xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<376320xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<376320xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<376320xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<376320xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<376320xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<376320xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<376320xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<376320xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<376320xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<376320xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<376320xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<376320xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<376320xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<376320xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<376320xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<376320xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<376320xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<376320xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<376320xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<376320xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<376320xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<376320xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<376320xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<376320xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<376320xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<376320xf32>
          %sdelta31 = arith.subf %svalue31, %anchor : f32
          %snext31 = arith.addf %scarry31, %sdelta31 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15, %snext16, %snext17, %snext18, %snext19, %snext20, %snext21, %snext22, %snext23, %snext24, %snext25, %snext26, %snext27, %snext28, %snext29, %snext30, %snext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult16 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult17 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult18 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult19 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult20 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult21 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult22 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult23 : f32
        %sumtree0_8 = arith.addf %sresult8, %sresult24 : f32
        %sumtree0_9 = arith.addf %sresult9, %sresult25 : f32
        %sumtree0_10 = arith.addf %sresult10, %sresult26 : f32
        %sumtree0_11 = arith.addf %sresult11, %sresult27 : f32
        %sumtree0_12 = arith.addf %sresult12, %sresult28 : f32
        %sumtree0_13 = arith.addf %sresult13, %sresult29 : f32
        %sumtree0_14 = arith.addf %sresult14, %sresult30 : f32
        %sumtree0_15 = arith.addf %sresult15, %sresult31 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_8 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_9 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_10 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_11 : f32
        %sumtree1_4 = arith.addf %sumtree0_4, %sumtree0_12 : f32
        %sumtree1_5 = arith.addf %sumtree0_5, %sumtree0_13 : f32
        %sumtree1_6 = arith.addf %sumtree0_6, %sumtree0_14 : f32
        %sumtree1_7 = arith.addf %sumtree0_7, %sumtree0_15 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_4 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_5 : f32
        %sumtree2_2 = arith.addf %sumtree1_2, %sumtree1_6 : f32
        %sumtree2_3 = arith.addf %sumtree1_3, %sumtree1_7 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_2 : f32
        %sumtree3_1 = arith.addf %sumtree2_1, %sumtree2_3 : f32
        %sumtree4_0 = arith.addf %sumtree3_0, %sumtree3_1 : f32
        %mean_delta = arith.divf %sumtree4_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<376320xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<376320xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<376320xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<376320xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<376320xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<376320xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<376320xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<376320xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<376320xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<376320xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<376320xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<376320xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<376320xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<376320xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<376320xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<376320xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<376320xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<376320xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<376320xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<376320xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<376320xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<376320xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<376320xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<376320xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<376320xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<376320xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<376320xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<376320xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<376320xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<376320xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<376320xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<376320xf32>
          %qdelta31 = arith.subf %qvalue31, %mean : f32
          %qsquare31 = arith.mulf %qdelta31, %qdelta31 : f32
          %qnext31 = arith.addf %qcarry31, %qsquare31 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15, %qnext16, %qnext17, %qnext18, %qnext19, %qnext20, %qnext21, %qnext22, %qnext23, %qnext24, %qnext25, %qnext26, %qnext27, %qnext28, %qnext29, %qnext30, %qnext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult16 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult17 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult18 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult19 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult20 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult21 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult22 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult23 : f32
        %sqtree0_8 = arith.addf %qresult8, %qresult24 : f32
        %sqtree0_9 = arith.addf %qresult9, %qresult25 : f32
        %sqtree0_10 = arith.addf %qresult10, %qresult26 : f32
        %sqtree0_11 = arith.addf %qresult11, %qresult27 : f32
        %sqtree0_12 = arith.addf %qresult12, %qresult28 : f32
        %sqtree0_13 = arith.addf %qresult13, %qresult29 : f32
        %sqtree0_14 = arith.addf %qresult14, %qresult30 : f32
        %sqtree0_15 = arith.addf %qresult15, %qresult31 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_8 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_9 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_10 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_11 : f32
        %sqtree1_4 = arith.addf %sqtree0_4, %sqtree0_12 : f32
        %sqtree1_5 = arith.addf %sqtree0_5, %sqtree0_13 : f32
        %sqtree1_6 = arith.addf %sqtree0_6, %sqtree0_14 : f32
        %sqtree1_7 = arith.addf %sqtree0_7, %sqtree0_15 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_4 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_5 : f32
        %sqtree2_2 = arith.addf %sqtree1_2, %sqtree1_6 : f32
        %sqtree2_3 = arith.addf %sqtree1_3, %sqtree1_7 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_2 : f32
        %sqtree3_1 = arith.addf %sqtree2_1, %sqtree2_3 : f32
        %sqtree4_0 = arith.addf %sqtree3_0, %sqtree3_1 : f32
        %variance = arith.divf %sqtree4_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<376320xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<768xf32>
        %bias = memref.load %beta[%column] : memref<768xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<376320xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @zeros_2(%output: memref<768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd0 = arith.addi %i, %zero : index
      %v = arith.constant 0x00000000 : f32
      memref.store %v, %output[%i] : memref<768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_2(%in_0: memref<768xf32>, %in_1: memref<768xf32>, %in_2: memref<768xf32>, %output: memref<2304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2304 = arith.constant 2304 : index
    %c1 = arith.constant 1 : index
    %c768 = arith.constant 768 : index
    %c1536 = arith.constant 1536 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2304 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c2304 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c768 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c768 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<768xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c768 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c768 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<768xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c768 : index
      %cb2 = arith.muli %lc2, %c1 : index
      %qb2 = arith.muli %q, %c768 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<768xf32>
      %lt1 = arith.cmpi ult, %c, %c1536 : index
      %v1 = arith.select %lt1, %x1, %x2 : f32
      %lt0 = arith.cmpi ult, %c, %c768 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<2304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_11(%a: memref<376320xf32>, %b: memref<1769472xf32>, %c: memref<1128960xf32>, %bias: memref<2304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 2304 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<376320xf32>
          %bv = memref.load %b[%b_index] : memref<1769472xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<2304xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<1128960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_2(%input: memref<1127424xf32, strided<[1], offset: ?>>, %output: memref<11760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 11760 : index
    %lanes = arith.constant 32 : index
    %sk = arith.constant 1 : index
    %k49 = arith.constant 49 : index
    %k2304 = arith.constant 2304 : index
    %k24 = arith.constant 24 : index
    %k32 = arith.constant 32 : index
    %k1176 = arith.constant 1176 : index
    %k112896 = arith.constant 112896 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_c2 = arith.remui %position, %k49 : index
        %p_t2 = arith.muli %p_c2, %k2304 : index
        %p_q1 = arith.divui %position, %k49 : index
        %p_c1 = arith.remui %p_q1, %k24 : index
        %p_t1 = arith.muli %p_c1, %k32 : index
        %p_q0 = arith.divui %position, %k1176 : index
        %p_t0 = arith.muli %p_q0, %k112896 : index
        %p_s0 = arith.addi %p_t2, %p_t1 : index
        %p_s1 = arith.addi %p_s0, %p_t0 : index
        %p_addr = arith.addi %p_s1, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<1127424xf32, strided<[1], offset: ?>>
          %square = arith.mulf %loaded, %loaded : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %root, %output[%out_index] : memref<11760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_52(%buf0: memref<11760xf32>, %buf1: memref<11760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fmin = arith.constant 0x2B8CBCCC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<11760xf32>
      %m_p = arith.cmpf ole, %x0, %fmin : f32
      %r = arith.select %m_p, %fmin, %x0 : f32
      memref.store %r, %buf1[%i] : memref<11760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_53(%buf0: memref<1127424xf32, strided<[1], offset: ?>>, %buf1: memref<11760xf32>, %buf2: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c768 = arith.constant 768 : index
    %c1176 = arith.constant 1176 : index
    %c2304 = arith.constant 2304 : index
    %c37632 = arith.constant 37632 : index
    %c112896 = arith.constant 112896 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c24 : index
      %a0_t2 = arith.muli %a0_c2, %c32 : index
      %a0_q1 = arith.divui %i, %c768 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c2304 : index
      %a0_q0 = arith.divui %i, %c37632 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c112896 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<1127424xf32, strided<[1], offset: ?>>
      %a1_q2 = arith.divui %i, %c32 : index
      %a1_c2 = arith.remui %a1_q2, %c24 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c768 : index
      %a1_c1 = arith.remui %a1_q1, %c49 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %a1_q0 = arith.divui %i, %c37632 : index
      %a1_c0 = arith.remui %a1_q0, %c10 : index
      %a1_t0 = arith.muli %a1_c0, %c1176 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<11760xf32>
      %r = arith.divf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_54(%buf0: memref<376320xf32>, %buf1: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c768 = arith.constant 768 : index
    %c1568 = arith.constant 1568 : index
    %c37632 = arith.constant 37632 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c768 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c24 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c37632 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c37632 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<376320xf32>
      memref.store %x0, %buf1[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_55(%buf0: memref<376320xf32>, %buf1: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c768 = arith.constant 768 : index
    %c1568 = arith.constant 1568 : index
    %c37632 = arith.constant 37632 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c49 : index
      %a0_t3 = arith.muli %a0_c3, %c768 : index
      %a0_q2 = arith.divui %i, %c49 : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c24 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c37632 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c37632 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<376320xf32>
      memref.store %x0, %buf1[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_11(%a: memref<376320xf32>, %b: memref<376320xf32>, %c: memref<576240xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 49 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<376320xf32>
          %bv = memref.load %b[%b_index] : memref<376320xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<576240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_56(%buf0: memref<24xf32>, %buf1: memref<1xf32>, %buf2: memref<24xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<24xf32>
      %a1_idx = arith.addi %zero, %zero : index
      %x1 = memref.load %buf1[%a1_idx] : memref<1xf32>
      %c_p = arith.cmpf ole, %x1, %x0 : f32
      %r = arith.select %c_p, %x1, %x0 : f32
      memref.store %r, %buf2[%i] : memref<24xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_57(%buf0: memref<24xf32>, %buf1: memref<24xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<24xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<24xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_58(%buf0: memref<576240xf32>, %buf1: memref<24xf32>, %buf2: memref<576240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<576240xf32>
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c24 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %x1 = memref.load %buf1[%a1_t1] : memref<24xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<576240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_12(%a: memref<86528xf32>, %b: memref<12288xf32>, %c: memref<4056xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 24 : index
    %pb = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<86528xf32>
          %bv = memref.load %b[%b_index] : memref<12288xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4056xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @index_rows_2(%table: memref<4056xf32>, %idx: memref<2401xi64>, %output: memref<57624xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 24 : index
    %rows = arith.constant 169 : index
    %t64 = arith.constant 169 : i64
    %z64 = arith.constant 0 : i64
    %initial = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %j0 = memref.load %idx[%outer] : memref<2401xi64>
      %neg = arith.cmpi slt, %j0, %z64 : i64
      %jt = arith.addi %j0, %t64 : i64
      %j = arith.select %neg, %jt, %j0 : i64
      %out_base = arith.muli %outer, %columns : index
      scf.for %position = %zero to %columns step %one {
        %v = scf.for %lane = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %lane64 = arith.index_castui %lane : index to i64
          %hit = arith.cmpi eq, %j, %lane64 : i64
          %row = arith.muli %lane, %columns : index
          %address = arith.addi %row, %position : index
          %x = memref.load %table[%address] : memref<4056xf32>
          %next = arith.select %hit, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %v, %output[%out_index] : memref<57624xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_59(%buf0: memref<57624xf32>, %buf1: memref<57624xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %c49 = arith.constant 49 : index
    %c1176 = arith.constant 1176 : index
    %c2401 = arith.constant 2401 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    %k0_f1 = arith.constant 0x3F800000 : f32
    %k0_fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c24 : index
      %a0_q1 = arith.divui %i, %c49 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c1176 : index
      %a0_q0 = arith.divui %i, %c2401 : index
      %a0_c0 = arith.remui %a0_q0, %c24 : index
      %a0_t0 = arith.muli %a0_c0, %c1 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<57624xf32>
      %t0_s_n = arith.cmpf ogt, %k0_f0, %x0 : f32
      %t0_s_m = arith.mulf %x0, %k0_fm1 : f32
      %t0_s_t = arith.select %t0_s_n, %x0, %t0_s_m : f32
      %t0_s_e = math.exp %t0_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t0_s_d = arith.addf %k0_f1, %t0_s_e : f32
      %t0_s_u = arith.select %t0_s_n, %t0_s_e, %k0_f1 : f32
      %tail0 = arith.divf %t0_s_u, %t0_s_d : f32
      memref.store %tail0, %buf1[%i] : memref<57624xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_60(%buf0: memref<57624xf32>, %buf1: memref<57624xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x41800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<57624xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<57624xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_61(%buf0: memref<576240xf32>, %buf1: memref<57624xf32>, %buf2: memref<576240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %c49 = arith.constant 49 : index
    %c2401 = arith.constant 2401 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<576240xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c49 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c49 : index
      %a1_c2 = arith.remui %a1_q2, %c49 : index
      %a1_t2 = arith.muli %a1_c2, %c49 : index
      %a1_q1 = arith.divui %i, %c2401 : index
      %a1_c1 = arith.remui %a1_q1, %c24 : index
      %a1_t1 = arith.muli %a1_c1, %c2401 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<57624xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<576240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row(%x: memref<576240xf32>, %y: memref<576240xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 49 : index
    %steps = arith.constant 49 : index
    %step_pitch = arith.constant 1 : index
    %col0 = arith.constant 0 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity) -> (f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<576240xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          scf.yield %np0_0 : f32
        } {kcert.id = "loop0.0.0"}
        %s0 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero) -> (f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<576240xf32>
          %dq0_0 = arith.subf %vq0_0, %m0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          scf.yield %nq0_0 : f32
        } {kcert.id = "loop0.0.1"}
        %inverse = arith.divf %unit, %s0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<576240xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<576240xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tensor_op_62(%buf0: memref<1127424xf32, strided<[1], offset: ?>>, %buf1: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c1568 = arith.constant 1568 : index
    %c2304 = arith.constant 2304 : index
    %c37632 = arith.constant 37632 : index
    %c112896 = arith.constant 112896 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c49 : index
      %a0_t2 = arith.muli %a0_c2, %c2304 : index
      %a0_q1 = arith.divui %i, %c1568 : index
      %a0_c1 = arith.remui %a0_q1, %c24 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c37632 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c112896 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<1127424xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_13(%a: memref<576240xf32>, %b: memref<376320xf32>, %c: memref<376320xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 49 : index
    %n = arith.constant 32 : index
    %rb = arith.constant 49 : index
    %sb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<576240xf32>
          %bv = memref.load %b[%b_index] : memref<376320xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_63(%buf0: memref<376320xf32>, %buf1: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    %c49 = arith.constant 49 : index
    %c768 = arith.constant 768 : index
    %c1568 = arith.constant 1568 : index
    %c37632 = arith.constant 37632 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c24 : index
      %a0_t2 = arith.muli %a0_c2, %c1568 : index
      %a0_q1 = arith.divui %i, %c768 : index
      %a0_c1 = arith.remui %a0_q1, %c49 : index
      %a0_t1 = arith.muli %a0_c1, %c32 : index
      %a0_q0 = arith.divui %i, %c37632 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c37632 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<376320xf32>
      memref.store %x0, %buf1[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_12(%a: memref<376320xf32>, %b: memref<589824xf32>, %c: memref<376320xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<376320xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_64(%buf0: memref<376320xf32>, %buf1: memref<376320xf32>, %buf2: memref<376320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<376320xf32>
      %x1 = memref.load %buf1[%i] : memref<376320xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<376320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_13(%a: memref<376320xf32>, %b: memref<2359296xf32>, %c: memref<1505280xf32>, %bias: memref<3072xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 3072 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<376320xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<3072xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<1505280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_65(%buf0: memref<1505280xf32>, %buf1: memref<1505280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fs = arith.constant 0x3F3504F3 : f32
    %fh = arith.constant 0x3F000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1505280xf32>
      %g_z = arith.mulf %x0, %fs : f32
      %g_e = math.erf %g_z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %g_h = arith.mulf %x0, %fh : f32
      %g_w = arith.addf %f1, %g_e : f32
      %r = arith.mulf %g_h, %g_w : f32
      memref.store %r, %buf1[%i] : memref<1505280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_14(%a: memref<1505280xf32>, %b: memref<2359296xf32>, %c: memref<376320xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3072 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 3072 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1505280xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<376320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_0(%x: memref<576240xf32>, %y: memref<576240xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 49 : index
    %steps = arith.constant 49 : index
    %step_pitch = arith.constant 1 : index
    %col0 = arith.constant 0 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity) -> (f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<576240xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          scf.yield %np0_0 : f32
        } {kcert.id = "loop0.0.0"}
        %s0 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero) -> (f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<576240xf32>
          %dq0_0 = arith.subf %vq0_0, %m0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          scf.yield %nq0_0 : f32
        } {kcert.id = "loop0.0.1"}
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<576240xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.divf %numerator, %s0 : f32
        memref.store %q, %y[%index] : memref<576240xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @reduce_3(%input: memref<376320xf32>, %output: memref<7680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 7680 : index
    %lanes = arith.constant 49 : index
    %sk = arith.constant 768 : index
    %k768 = arith.constant 768 : index
    %k1 = arith.constant 1 : index
    %k37632 = arith.constant 37632 : index
    %k0 = arith.constant 0 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x42440000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_c1 = arith.remui %position, %k768 : index
        %p_t1 = arith.muli %p_c1, %k1 : index
        %p_q0 = arith.divui %position, %k768 : index
        %p_t0 = arith.muli %p_q0, %k37632 : index
        %p_s0 = arith.addi %p_t1, %p_t0 : index
        %p_addr = arith.addi %p_s0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<376320xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %quotient = arith.divf %total, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %quotient, %output[%out_index] : memref<7680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gemm_warp(%x: memref<7680xf32>, %w: memref<768000xf32>, %bias: memref<1000xf32>, %out: memref<10000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1000 : index
    %steps = arith.constant 6 : index
    %step_pitch = arith.constant 128 : index
    %x_pitch = arith.constant 768 : index
    %w_pitch = arith.constant 768 : index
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
          %xv0 = memref.load %x[%xi0] : memref<7680xf32>
          %wv0 = memref.load %w[%wi0] : memref<768000xf32>
          %sum0 = math.fma %xv0, %wv0, %acc0 : f32
          %xi1 = arith.addi %x_step, %column1 : index
          %wi1 = arith.addi %w_step, %column1 : index
          %xv1 = memref.load %x[%xi1] : memref<7680xf32>
          %wv1 = memref.load %w[%wi1] : memref<768000xf32>
          %sum1 = math.fma %xv1, %wv1, %sum0 : f32
          %xi2 = arith.addi %x_step, %column2 : index
          %wi2 = arith.addi %w_step, %column2 : index
          %xv2 = memref.load %x[%xi2] : memref<7680xf32>
          %wv2 = memref.load %w[%wi2] : memref<768000xf32>
          %sum2 = math.fma %xv2, %wv2, %sum1 : f32
          %xi3 = arith.addi %x_step, %column3 : index
          %wi3 = arith.addi %w_step, %column3 : index
          %xv3 = memref.load %x[%xi3] : memref<7680xf32>
          %wv3 = memref.load %w[%wi3] : memref<768000xf32>
          %sum3 = math.fma %xv3, %wv3, %sum2 : f32
          %first0 = arith.cmpi eq, %column0, %zero : index
          %bsel0 = arith.select %first0, %bv, %initial : f32
          %xi4 = arith.addi %x_step, %column4 : index
          %wi4 = arith.addi %w_step, %column4 : index
          %xv4 = memref.load %x[%xi4] : memref<7680xf32>
          %wv4 = memref.load %w[%wi4] : memref<768000xf32>
          %sum4 = math.fma %xv4, %wv4, %acc1 : f32
          %xi5 = arith.addi %x_step, %column5 : index
          %wi5 = arith.addi %w_step, %column5 : index
          %xv5 = memref.load %x[%xi5] : memref<7680xf32>
          %wv5 = memref.load %w[%wi5] : memref<768000xf32>
          %sum5 = math.fma %xv5, %wv5, %sum4 : f32
          %xi6 = arith.addi %x_step, %column6 : index
          %wi6 = arith.addi %w_step, %column6 : index
          %xv6 = memref.load %x[%xi6] : memref<7680xf32>
          %wv6 = memref.load %w[%wi6] : memref<768000xf32>
          %sum6 = math.fma %xv6, %wv6, %sum5 : f32
          %xi7 = arith.addi %x_step, %column7 : index
          %wi7 = arith.addi %w_step, %column7 : index
          %xv7 = memref.load %x[%xi7] : memref<7680xf32>
          %wv7 = memref.load %w[%wi7] : memref<768000xf32>
          %sum7 = math.fma %xv7, %wv7, %sum6 : f32
          %first1 = arith.cmpi eq, %column4, %zero : index
          %bsel1 = arith.select %first1, %bv, %initial : f32
          %xi8 = arith.addi %x_step, %column8 : index
          %wi8 = arith.addi %w_step, %column8 : index
          %xv8 = memref.load %x[%xi8] : memref<7680xf32>
          %wv8 = memref.load %w[%wi8] : memref<768000xf32>
          %sum8 = math.fma %xv8, %wv8, %acc2 : f32
          %xi9 = arith.addi %x_step, %column9 : index
          %wi9 = arith.addi %w_step, %column9 : index
          %xv9 = memref.load %x[%xi9] : memref<7680xf32>
          %wv9 = memref.load %w[%wi9] : memref<768000xf32>
          %sum9 = math.fma %xv9, %wv9, %sum8 : f32
          %xi10 = arith.addi %x_step, %column10 : index
          %wi10 = arith.addi %w_step, %column10 : index
          %xv10 = memref.load %x[%xi10] : memref<7680xf32>
          %wv10 = memref.load %w[%wi10] : memref<768000xf32>
          %sum10 = math.fma %xv10, %wv10, %sum9 : f32
          %xi11 = arith.addi %x_step, %column11 : index
          %wi11 = arith.addi %w_step, %column11 : index
          %xv11 = memref.load %x[%xi11] : memref<7680xf32>
          %wv11 = memref.load %w[%wi11] : memref<768000xf32>
          %sum11 = math.fma %xv11, %wv11, %sum10 : f32
          %first2 = arith.cmpi eq, %column8, %zero : index
          %bsel2 = arith.select %first2, %bv, %initial : f32
          %xi12 = arith.addi %x_step, %column12 : index
          %wi12 = arith.addi %w_step, %column12 : index
          %xv12 = memref.load %x[%xi12] : memref<7680xf32>
          %wv12 = memref.load %w[%wi12] : memref<768000xf32>
          %sum12 = math.fma %xv12, %wv12, %acc3 : f32
          %xi13 = arith.addi %x_step, %column13 : index
          %wi13 = arith.addi %w_step, %column13 : index
          %xv13 = memref.load %x[%xi13] : memref<7680xf32>
          %wv13 = memref.load %w[%wi13] : memref<768000xf32>
          %sum13 = math.fma %xv13, %wv13, %sum12 : f32
          %xi14 = arith.addi %x_step, %column14 : index
          %wi14 = arith.addi %w_step, %column14 : index
          %xv14 = memref.load %x[%xi14] : memref<7680xf32>
          %wv14 = memref.load %w[%wi14] : memref<768000xf32>
          %sum14 = math.fma %xv14, %wv14, %sum13 : f32
          %xi15 = arith.addi %x_step, %column15 : index
          %wi15 = arith.addi %w_step, %column15 : index
          %xv15 = memref.load %x[%xi15] : memref<7680xf32>
          %wv15 = memref.load %w[%wi15] : memref<768000xf32>
          %sum15 = math.fma %xv15, %wv15, %sum14 : f32
          %first3 = arith.cmpi eq, %column12, %zero : index
          %bsel3 = arith.select %first3, %bv, %initial : f32
          %xi16 = arith.addi %x_step, %column16 : index
          %wi16 = arith.addi %w_step, %column16 : index
          %xv16 = memref.load %x[%xi16] : memref<7680xf32>
          %wv16 = memref.load %w[%wi16] : memref<768000xf32>
          %sum16 = math.fma %xv16, %wv16, %acc4 : f32
          %xi17 = arith.addi %x_step, %column17 : index
          %wi17 = arith.addi %w_step, %column17 : index
          %xv17 = memref.load %x[%xi17] : memref<7680xf32>
          %wv17 = memref.load %w[%wi17] : memref<768000xf32>
          %sum17 = math.fma %xv17, %wv17, %sum16 : f32
          %xi18 = arith.addi %x_step, %column18 : index
          %wi18 = arith.addi %w_step, %column18 : index
          %xv18 = memref.load %x[%xi18] : memref<7680xf32>
          %wv18 = memref.load %w[%wi18] : memref<768000xf32>
          %sum18 = math.fma %xv18, %wv18, %sum17 : f32
          %xi19 = arith.addi %x_step, %column19 : index
          %wi19 = arith.addi %w_step, %column19 : index
          %xv19 = memref.load %x[%xi19] : memref<7680xf32>
          %wv19 = memref.load %w[%wi19] : memref<768000xf32>
          %sum19 = math.fma %xv19, %wv19, %sum18 : f32
          %first4 = arith.cmpi eq, %column16, %zero : index
          %bsel4 = arith.select %first4, %bv, %initial : f32
          %xi20 = arith.addi %x_step, %column20 : index
          %wi20 = arith.addi %w_step, %column20 : index
          %xv20 = memref.load %x[%xi20] : memref<7680xf32>
          %wv20 = memref.load %w[%wi20] : memref<768000xf32>
          %sum20 = math.fma %xv20, %wv20, %acc5 : f32
          %xi21 = arith.addi %x_step, %column21 : index
          %wi21 = arith.addi %w_step, %column21 : index
          %xv21 = memref.load %x[%xi21] : memref<7680xf32>
          %wv21 = memref.load %w[%wi21] : memref<768000xf32>
          %sum21 = math.fma %xv21, %wv21, %sum20 : f32
          %xi22 = arith.addi %x_step, %column22 : index
          %wi22 = arith.addi %w_step, %column22 : index
          %xv22 = memref.load %x[%xi22] : memref<7680xf32>
          %wv22 = memref.load %w[%wi22] : memref<768000xf32>
          %sum22 = math.fma %xv22, %wv22, %sum21 : f32
          %xi23 = arith.addi %x_step, %column23 : index
          %wi23 = arith.addi %w_step, %column23 : index
          %xv23 = memref.load %x[%xi23] : memref<7680xf32>
          %wv23 = memref.load %w[%wi23] : memref<768000xf32>
          %sum23 = math.fma %xv23, %wv23, %sum22 : f32
          %first5 = arith.cmpi eq, %column20, %zero : index
          %bsel5 = arith.select %first5, %bv, %initial : f32
          %xi24 = arith.addi %x_step, %column24 : index
          %wi24 = arith.addi %w_step, %column24 : index
          %xv24 = memref.load %x[%xi24] : memref<7680xf32>
          %wv24 = memref.load %w[%wi24] : memref<768000xf32>
          %sum24 = math.fma %xv24, %wv24, %acc6 : f32
          %xi25 = arith.addi %x_step, %column25 : index
          %wi25 = arith.addi %w_step, %column25 : index
          %xv25 = memref.load %x[%xi25] : memref<7680xf32>
          %wv25 = memref.load %w[%wi25] : memref<768000xf32>
          %sum25 = math.fma %xv25, %wv25, %sum24 : f32
          %xi26 = arith.addi %x_step, %column26 : index
          %wi26 = arith.addi %w_step, %column26 : index
          %xv26 = memref.load %x[%xi26] : memref<7680xf32>
          %wv26 = memref.load %w[%wi26] : memref<768000xf32>
          %sum26 = math.fma %xv26, %wv26, %sum25 : f32
          %xi27 = arith.addi %x_step, %column27 : index
          %wi27 = arith.addi %w_step, %column27 : index
          %xv27 = memref.load %x[%xi27] : memref<7680xf32>
          %wv27 = memref.load %w[%wi27] : memref<768000xf32>
          %sum27 = math.fma %xv27, %wv27, %sum26 : f32
          %first6 = arith.cmpi eq, %column24, %zero : index
          %bsel6 = arith.select %first6, %bv, %initial : f32
          %xi28 = arith.addi %x_step, %column28 : index
          %wi28 = arith.addi %w_step, %column28 : index
          %xv28 = memref.load %x[%xi28] : memref<7680xf32>
          %wv28 = memref.load %w[%wi28] : memref<768000xf32>
          %sum28 = math.fma %xv28, %wv28, %acc7 : f32
          %xi29 = arith.addi %x_step, %column29 : index
          %wi29 = arith.addi %w_step, %column29 : index
          %xv29 = memref.load %x[%xi29] : memref<7680xf32>
          %wv29 = memref.load %w[%wi29] : memref<768000xf32>
          %sum29 = math.fma %xv29, %wv29, %sum28 : f32
          %xi30 = arith.addi %x_step, %column30 : index
          %wi30 = arith.addi %w_step, %column30 : index
          %xv30 = memref.load %x[%xi30] : memref<7680xf32>
          %wv30 = memref.load %w[%wi30] : memref<768000xf32>
          %sum30 = math.fma %xv30, %wv30, %sum29 : f32
          %xi31 = arith.addi %x_step, %column31 : index
          %wi31 = arith.addi %w_step, %column31 : index
          %xv31 = memref.load %x[%xi31] : memref<7680xf32>
          %wv31 = memref.load %w[%wi31] : memref<768000xf32>
          %sum31 = math.fma %xv31, %wv31, %sum30 : f32
          %first7 = arith.cmpi eq, %column28, %zero : index
          %bsel7 = arith.select %first7, %bv, %initial : f32
          %xi32 = arith.addi %x_step, %column32 : index
          %wi32 = arith.addi %w_step, %column32 : index
          %xv32 = memref.load %x[%xi32] : memref<7680xf32>
          %wv32 = memref.load %w[%wi32] : memref<768000xf32>
          %sum32 = math.fma %xv32, %wv32, %acc8 : f32
          %xi33 = arith.addi %x_step, %column33 : index
          %wi33 = arith.addi %w_step, %column33 : index
          %xv33 = memref.load %x[%xi33] : memref<7680xf32>
          %wv33 = memref.load %w[%wi33] : memref<768000xf32>
          %sum33 = math.fma %xv33, %wv33, %sum32 : f32
          %xi34 = arith.addi %x_step, %column34 : index
          %wi34 = arith.addi %w_step, %column34 : index
          %xv34 = memref.load %x[%xi34] : memref<7680xf32>
          %wv34 = memref.load %w[%wi34] : memref<768000xf32>
          %sum34 = math.fma %xv34, %wv34, %sum33 : f32
          %xi35 = arith.addi %x_step, %column35 : index
          %wi35 = arith.addi %w_step, %column35 : index
          %xv35 = memref.load %x[%xi35] : memref<7680xf32>
          %wv35 = memref.load %w[%wi35] : memref<768000xf32>
          %sum35 = math.fma %xv35, %wv35, %sum34 : f32
          %first8 = arith.cmpi eq, %column32, %zero : index
          %bsel8 = arith.select %first8, %bv, %initial : f32
          %xi36 = arith.addi %x_step, %column36 : index
          %wi36 = arith.addi %w_step, %column36 : index
          %xv36 = memref.load %x[%xi36] : memref<7680xf32>
          %wv36 = memref.load %w[%wi36] : memref<768000xf32>
          %sum36 = math.fma %xv36, %wv36, %acc9 : f32
          %xi37 = arith.addi %x_step, %column37 : index
          %wi37 = arith.addi %w_step, %column37 : index
          %xv37 = memref.load %x[%xi37] : memref<7680xf32>
          %wv37 = memref.load %w[%wi37] : memref<768000xf32>
          %sum37 = math.fma %xv37, %wv37, %sum36 : f32
          %xi38 = arith.addi %x_step, %column38 : index
          %wi38 = arith.addi %w_step, %column38 : index
          %xv38 = memref.load %x[%xi38] : memref<7680xf32>
          %wv38 = memref.load %w[%wi38] : memref<768000xf32>
          %sum38 = math.fma %xv38, %wv38, %sum37 : f32
          %xi39 = arith.addi %x_step, %column39 : index
          %wi39 = arith.addi %w_step, %column39 : index
          %xv39 = memref.load %x[%xi39] : memref<7680xf32>
          %wv39 = memref.load %w[%wi39] : memref<768000xf32>
          %sum39 = math.fma %xv39, %wv39, %sum38 : f32
          %first9 = arith.cmpi eq, %column36, %zero : index
          %bsel9 = arith.select %first9, %bv, %initial : f32
          %xi40 = arith.addi %x_step, %column40 : index
          %wi40 = arith.addi %w_step, %column40 : index
          %xv40 = memref.load %x[%xi40] : memref<7680xf32>
          %wv40 = memref.load %w[%wi40] : memref<768000xf32>
          %sum40 = math.fma %xv40, %wv40, %acc10 : f32
          %xi41 = arith.addi %x_step, %column41 : index
          %wi41 = arith.addi %w_step, %column41 : index
          %xv41 = memref.load %x[%xi41] : memref<7680xf32>
          %wv41 = memref.load %w[%wi41] : memref<768000xf32>
          %sum41 = math.fma %xv41, %wv41, %sum40 : f32
          %xi42 = arith.addi %x_step, %column42 : index
          %wi42 = arith.addi %w_step, %column42 : index
          %xv42 = memref.load %x[%xi42] : memref<7680xf32>
          %wv42 = memref.load %w[%wi42] : memref<768000xf32>
          %sum42 = math.fma %xv42, %wv42, %sum41 : f32
          %xi43 = arith.addi %x_step, %column43 : index
          %wi43 = arith.addi %w_step, %column43 : index
          %xv43 = memref.load %x[%xi43] : memref<7680xf32>
          %wv43 = memref.load %w[%wi43] : memref<768000xf32>
          %sum43 = math.fma %xv43, %wv43, %sum42 : f32
          %first10 = arith.cmpi eq, %column40, %zero : index
          %bsel10 = arith.select %first10, %bv, %initial : f32
          %xi44 = arith.addi %x_step, %column44 : index
          %wi44 = arith.addi %w_step, %column44 : index
          %xv44 = memref.load %x[%xi44] : memref<7680xf32>
          %wv44 = memref.load %w[%wi44] : memref<768000xf32>
          %sum44 = math.fma %xv44, %wv44, %acc11 : f32
          %xi45 = arith.addi %x_step, %column45 : index
          %wi45 = arith.addi %w_step, %column45 : index
          %xv45 = memref.load %x[%xi45] : memref<7680xf32>
          %wv45 = memref.load %w[%wi45] : memref<768000xf32>
          %sum45 = math.fma %xv45, %wv45, %sum44 : f32
          %xi46 = arith.addi %x_step, %column46 : index
          %wi46 = arith.addi %w_step, %column46 : index
          %xv46 = memref.load %x[%xi46] : memref<7680xf32>
          %wv46 = memref.load %w[%wi46] : memref<768000xf32>
          %sum46 = math.fma %xv46, %wv46, %sum45 : f32
          %xi47 = arith.addi %x_step, %column47 : index
          %wi47 = arith.addi %w_step, %column47 : index
          %xv47 = memref.load %x[%xi47] : memref<7680xf32>
          %wv47 = memref.load %w[%wi47] : memref<768000xf32>
          %sum47 = math.fma %xv47, %wv47, %sum46 : f32
          %first11 = arith.cmpi eq, %column44, %zero : index
          %bsel11 = arith.select %first11, %bv, %initial : f32
          %xi48 = arith.addi %x_step, %column48 : index
          %wi48 = arith.addi %w_step, %column48 : index
          %xv48 = memref.load %x[%xi48] : memref<7680xf32>
          %wv48 = memref.load %w[%wi48] : memref<768000xf32>
          %sum48 = math.fma %xv48, %wv48, %acc12 : f32
          %xi49 = arith.addi %x_step, %column49 : index
          %wi49 = arith.addi %w_step, %column49 : index
          %xv49 = memref.load %x[%xi49] : memref<7680xf32>
          %wv49 = memref.load %w[%wi49] : memref<768000xf32>
          %sum49 = math.fma %xv49, %wv49, %sum48 : f32
          %xi50 = arith.addi %x_step, %column50 : index
          %wi50 = arith.addi %w_step, %column50 : index
          %xv50 = memref.load %x[%xi50] : memref<7680xf32>
          %wv50 = memref.load %w[%wi50] : memref<768000xf32>
          %sum50 = math.fma %xv50, %wv50, %sum49 : f32
          %xi51 = arith.addi %x_step, %column51 : index
          %wi51 = arith.addi %w_step, %column51 : index
          %xv51 = memref.load %x[%xi51] : memref<7680xf32>
          %wv51 = memref.load %w[%wi51] : memref<768000xf32>
          %sum51 = math.fma %xv51, %wv51, %sum50 : f32
          %first12 = arith.cmpi eq, %column48, %zero : index
          %bsel12 = arith.select %first12, %bv, %initial : f32
          %xi52 = arith.addi %x_step, %column52 : index
          %wi52 = arith.addi %w_step, %column52 : index
          %xv52 = memref.load %x[%xi52] : memref<7680xf32>
          %wv52 = memref.load %w[%wi52] : memref<768000xf32>
          %sum52 = math.fma %xv52, %wv52, %acc13 : f32
          %xi53 = arith.addi %x_step, %column53 : index
          %wi53 = arith.addi %w_step, %column53 : index
          %xv53 = memref.load %x[%xi53] : memref<7680xf32>
          %wv53 = memref.load %w[%wi53] : memref<768000xf32>
          %sum53 = math.fma %xv53, %wv53, %sum52 : f32
          %xi54 = arith.addi %x_step, %column54 : index
          %wi54 = arith.addi %w_step, %column54 : index
          %xv54 = memref.load %x[%xi54] : memref<7680xf32>
          %wv54 = memref.load %w[%wi54] : memref<768000xf32>
          %sum54 = math.fma %xv54, %wv54, %sum53 : f32
          %xi55 = arith.addi %x_step, %column55 : index
          %wi55 = arith.addi %w_step, %column55 : index
          %xv55 = memref.load %x[%xi55] : memref<7680xf32>
          %wv55 = memref.load %w[%wi55] : memref<768000xf32>
          %sum55 = math.fma %xv55, %wv55, %sum54 : f32
          %first13 = arith.cmpi eq, %column52, %zero : index
          %bsel13 = arith.select %first13, %bv, %initial : f32
          %xi56 = arith.addi %x_step, %column56 : index
          %wi56 = arith.addi %w_step, %column56 : index
          %xv56 = memref.load %x[%xi56] : memref<7680xf32>
          %wv56 = memref.load %w[%wi56] : memref<768000xf32>
          %sum56 = math.fma %xv56, %wv56, %acc14 : f32
          %xi57 = arith.addi %x_step, %column57 : index
          %wi57 = arith.addi %w_step, %column57 : index
          %xv57 = memref.load %x[%xi57] : memref<7680xf32>
          %wv57 = memref.load %w[%wi57] : memref<768000xf32>
          %sum57 = math.fma %xv57, %wv57, %sum56 : f32
          %xi58 = arith.addi %x_step, %column58 : index
          %wi58 = arith.addi %w_step, %column58 : index
          %xv58 = memref.load %x[%xi58] : memref<7680xf32>
          %wv58 = memref.load %w[%wi58] : memref<768000xf32>
          %sum58 = math.fma %xv58, %wv58, %sum57 : f32
          %xi59 = arith.addi %x_step, %column59 : index
          %wi59 = arith.addi %w_step, %column59 : index
          %xv59 = memref.load %x[%xi59] : memref<7680xf32>
          %wv59 = memref.load %w[%wi59] : memref<768000xf32>
          %sum59 = math.fma %xv59, %wv59, %sum58 : f32
          %first14 = arith.cmpi eq, %column56, %zero : index
          %bsel14 = arith.select %first14, %bv, %initial : f32
          %xi60 = arith.addi %x_step, %column60 : index
          %wi60 = arith.addi %w_step, %column60 : index
          %xv60 = memref.load %x[%xi60] : memref<7680xf32>
          %wv60 = memref.load %w[%wi60] : memref<768000xf32>
          %sum60 = math.fma %xv60, %wv60, %acc15 : f32
          %xi61 = arith.addi %x_step, %column61 : index
          %wi61 = arith.addi %w_step, %column61 : index
          %xv61 = memref.load %x[%xi61] : memref<7680xf32>
          %wv61 = memref.load %w[%wi61] : memref<768000xf32>
          %sum61 = math.fma %xv61, %wv61, %sum60 : f32
          %xi62 = arith.addi %x_step, %column62 : index
          %wi62 = arith.addi %w_step, %column62 : index
          %xv62 = memref.load %x[%xi62] : memref<7680xf32>
          %wv62 = memref.load %w[%wi62] : memref<768000xf32>
          %sum62 = math.fma %xv62, %wv62, %sum61 : f32
          %xi63 = arith.addi %x_step, %column63 : index
          %wi63 = arith.addi %w_step, %column63 : index
          %xv63 = memref.load %x[%xi63] : memref<7680xf32>
          %wv63 = memref.load %w[%wi63] : memref<768000xf32>
          %sum63 = math.fma %xv63, %wv63, %sum62 : f32
          %first15 = arith.cmpi eq, %column60, %zero : index
          %bsel15 = arith.select %first15, %bv, %initial : f32
          %xi64 = arith.addi %x_step, %column64 : index
          %wi64 = arith.addi %w_step, %column64 : index
          %xv64 = memref.load %x[%xi64] : memref<7680xf32>
          %wv64 = memref.load %w[%wi64] : memref<768000xf32>
          %sum64 = math.fma %xv64, %wv64, %acc16 : f32
          %xi65 = arith.addi %x_step, %column65 : index
          %wi65 = arith.addi %w_step, %column65 : index
          %xv65 = memref.load %x[%xi65] : memref<7680xf32>
          %wv65 = memref.load %w[%wi65] : memref<768000xf32>
          %sum65 = math.fma %xv65, %wv65, %sum64 : f32
          %xi66 = arith.addi %x_step, %column66 : index
          %wi66 = arith.addi %w_step, %column66 : index
          %xv66 = memref.load %x[%xi66] : memref<7680xf32>
          %wv66 = memref.load %w[%wi66] : memref<768000xf32>
          %sum66 = math.fma %xv66, %wv66, %sum65 : f32
          %xi67 = arith.addi %x_step, %column67 : index
          %wi67 = arith.addi %w_step, %column67 : index
          %xv67 = memref.load %x[%xi67] : memref<7680xf32>
          %wv67 = memref.load %w[%wi67] : memref<768000xf32>
          %sum67 = math.fma %xv67, %wv67, %sum66 : f32
          %first16 = arith.cmpi eq, %column64, %zero : index
          %bsel16 = arith.select %first16, %bv, %initial : f32
          %xi68 = arith.addi %x_step, %column68 : index
          %wi68 = arith.addi %w_step, %column68 : index
          %xv68 = memref.load %x[%xi68] : memref<7680xf32>
          %wv68 = memref.load %w[%wi68] : memref<768000xf32>
          %sum68 = math.fma %xv68, %wv68, %acc17 : f32
          %xi69 = arith.addi %x_step, %column69 : index
          %wi69 = arith.addi %w_step, %column69 : index
          %xv69 = memref.load %x[%xi69] : memref<7680xf32>
          %wv69 = memref.load %w[%wi69] : memref<768000xf32>
          %sum69 = math.fma %xv69, %wv69, %sum68 : f32
          %xi70 = arith.addi %x_step, %column70 : index
          %wi70 = arith.addi %w_step, %column70 : index
          %xv70 = memref.load %x[%xi70] : memref<7680xf32>
          %wv70 = memref.load %w[%wi70] : memref<768000xf32>
          %sum70 = math.fma %xv70, %wv70, %sum69 : f32
          %xi71 = arith.addi %x_step, %column71 : index
          %wi71 = arith.addi %w_step, %column71 : index
          %xv71 = memref.load %x[%xi71] : memref<7680xf32>
          %wv71 = memref.load %w[%wi71] : memref<768000xf32>
          %sum71 = math.fma %xv71, %wv71, %sum70 : f32
          %first17 = arith.cmpi eq, %column68, %zero : index
          %bsel17 = arith.select %first17, %bv, %initial : f32
          %xi72 = arith.addi %x_step, %column72 : index
          %wi72 = arith.addi %w_step, %column72 : index
          %xv72 = memref.load %x[%xi72] : memref<7680xf32>
          %wv72 = memref.load %w[%wi72] : memref<768000xf32>
          %sum72 = math.fma %xv72, %wv72, %acc18 : f32
          %xi73 = arith.addi %x_step, %column73 : index
          %wi73 = arith.addi %w_step, %column73 : index
          %xv73 = memref.load %x[%xi73] : memref<7680xf32>
          %wv73 = memref.load %w[%wi73] : memref<768000xf32>
          %sum73 = math.fma %xv73, %wv73, %sum72 : f32
          %xi74 = arith.addi %x_step, %column74 : index
          %wi74 = arith.addi %w_step, %column74 : index
          %xv74 = memref.load %x[%xi74] : memref<7680xf32>
          %wv74 = memref.load %w[%wi74] : memref<768000xf32>
          %sum74 = math.fma %xv74, %wv74, %sum73 : f32
          %xi75 = arith.addi %x_step, %column75 : index
          %wi75 = arith.addi %w_step, %column75 : index
          %xv75 = memref.load %x[%xi75] : memref<7680xf32>
          %wv75 = memref.load %w[%wi75] : memref<768000xf32>
          %sum75 = math.fma %xv75, %wv75, %sum74 : f32
          %first18 = arith.cmpi eq, %column72, %zero : index
          %bsel18 = arith.select %first18, %bv, %initial : f32
          %xi76 = arith.addi %x_step, %column76 : index
          %wi76 = arith.addi %w_step, %column76 : index
          %xv76 = memref.load %x[%xi76] : memref<7680xf32>
          %wv76 = memref.load %w[%wi76] : memref<768000xf32>
          %sum76 = math.fma %xv76, %wv76, %acc19 : f32
          %xi77 = arith.addi %x_step, %column77 : index
          %wi77 = arith.addi %w_step, %column77 : index
          %xv77 = memref.load %x[%xi77] : memref<7680xf32>
          %wv77 = memref.load %w[%wi77] : memref<768000xf32>
          %sum77 = math.fma %xv77, %wv77, %sum76 : f32
          %xi78 = arith.addi %x_step, %column78 : index
          %wi78 = arith.addi %w_step, %column78 : index
          %xv78 = memref.load %x[%xi78] : memref<7680xf32>
          %wv78 = memref.load %w[%wi78] : memref<768000xf32>
          %sum78 = math.fma %xv78, %wv78, %sum77 : f32
          %xi79 = arith.addi %x_step, %column79 : index
          %wi79 = arith.addi %w_step, %column79 : index
          %xv79 = memref.load %x[%xi79] : memref<7680xf32>
          %wv79 = memref.load %w[%wi79] : memref<768000xf32>
          %sum79 = math.fma %xv79, %wv79, %sum78 : f32
          %first19 = arith.cmpi eq, %column76, %zero : index
          %bsel19 = arith.select %first19, %bv, %initial : f32
          %xi80 = arith.addi %x_step, %column80 : index
          %wi80 = arith.addi %w_step, %column80 : index
          %xv80 = memref.load %x[%xi80] : memref<7680xf32>
          %wv80 = memref.load %w[%wi80] : memref<768000xf32>
          %sum80 = math.fma %xv80, %wv80, %acc20 : f32
          %xi81 = arith.addi %x_step, %column81 : index
          %wi81 = arith.addi %w_step, %column81 : index
          %xv81 = memref.load %x[%xi81] : memref<7680xf32>
          %wv81 = memref.load %w[%wi81] : memref<768000xf32>
          %sum81 = math.fma %xv81, %wv81, %sum80 : f32
          %xi82 = arith.addi %x_step, %column82 : index
          %wi82 = arith.addi %w_step, %column82 : index
          %xv82 = memref.load %x[%xi82] : memref<7680xf32>
          %wv82 = memref.load %w[%wi82] : memref<768000xf32>
          %sum82 = math.fma %xv82, %wv82, %sum81 : f32
          %xi83 = arith.addi %x_step, %column83 : index
          %wi83 = arith.addi %w_step, %column83 : index
          %xv83 = memref.load %x[%xi83] : memref<7680xf32>
          %wv83 = memref.load %w[%wi83] : memref<768000xf32>
          %sum83 = math.fma %xv83, %wv83, %sum82 : f32
          %first20 = arith.cmpi eq, %column80, %zero : index
          %bsel20 = arith.select %first20, %bv, %initial : f32
          %xi84 = arith.addi %x_step, %column84 : index
          %wi84 = arith.addi %w_step, %column84 : index
          %xv84 = memref.load %x[%xi84] : memref<7680xf32>
          %wv84 = memref.load %w[%wi84] : memref<768000xf32>
          %sum84 = math.fma %xv84, %wv84, %acc21 : f32
          %xi85 = arith.addi %x_step, %column85 : index
          %wi85 = arith.addi %w_step, %column85 : index
          %xv85 = memref.load %x[%xi85] : memref<7680xf32>
          %wv85 = memref.load %w[%wi85] : memref<768000xf32>
          %sum85 = math.fma %xv85, %wv85, %sum84 : f32
          %xi86 = arith.addi %x_step, %column86 : index
          %wi86 = arith.addi %w_step, %column86 : index
          %xv86 = memref.load %x[%xi86] : memref<7680xf32>
          %wv86 = memref.load %w[%wi86] : memref<768000xf32>
          %sum86 = math.fma %xv86, %wv86, %sum85 : f32
          %xi87 = arith.addi %x_step, %column87 : index
          %wi87 = arith.addi %w_step, %column87 : index
          %xv87 = memref.load %x[%xi87] : memref<7680xf32>
          %wv87 = memref.load %w[%wi87] : memref<768000xf32>
          %sum87 = math.fma %xv87, %wv87, %sum86 : f32
          %first21 = arith.cmpi eq, %column84, %zero : index
          %bsel21 = arith.select %first21, %bv, %initial : f32
          %xi88 = arith.addi %x_step, %column88 : index
          %wi88 = arith.addi %w_step, %column88 : index
          %xv88 = memref.load %x[%xi88] : memref<7680xf32>
          %wv88 = memref.load %w[%wi88] : memref<768000xf32>
          %sum88 = math.fma %xv88, %wv88, %acc22 : f32
          %xi89 = arith.addi %x_step, %column89 : index
          %wi89 = arith.addi %w_step, %column89 : index
          %xv89 = memref.load %x[%xi89] : memref<7680xf32>
          %wv89 = memref.load %w[%wi89] : memref<768000xf32>
          %sum89 = math.fma %xv89, %wv89, %sum88 : f32
          %xi90 = arith.addi %x_step, %column90 : index
          %wi90 = arith.addi %w_step, %column90 : index
          %xv90 = memref.load %x[%xi90] : memref<7680xf32>
          %wv90 = memref.load %w[%wi90] : memref<768000xf32>
          %sum90 = math.fma %xv90, %wv90, %sum89 : f32
          %xi91 = arith.addi %x_step, %column91 : index
          %wi91 = arith.addi %w_step, %column91 : index
          %xv91 = memref.load %x[%xi91] : memref<7680xf32>
          %wv91 = memref.load %w[%wi91] : memref<768000xf32>
          %sum91 = math.fma %xv91, %wv91, %sum90 : f32
          %first22 = arith.cmpi eq, %column88, %zero : index
          %bsel22 = arith.select %first22, %bv, %initial : f32
          %xi92 = arith.addi %x_step, %column92 : index
          %wi92 = arith.addi %w_step, %column92 : index
          %xv92 = memref.load %x[%xi92] : memref<7680xf32>
          %wv92 = memref.load %w[%wi92] : memref<768000xf32>
          %sum92 = math.fma %xv92, %wv92, %acc23 : f32
          %xi93 = arith.addi %x_step, %column93 : index
          %wi93 = arith.addi %w_step, %column93 : index
          %xv93 = memref.load %x[%xi93] : memref<7680xf32>
          %wv93 = memref.load %w[%wi93] : memref<768000xf32>
          %sum93 = math.fma %xv93, %wv93, %sum92 : f32
          %xi94 = arith.addi %x_step, %column94 : index
          %wi94 = arith.addi %w_step, %column94 : index
          %xv94 = memref.load %x[%xi94] : memref<7680xf32>
          %wv94 = memref.load %w[%wi94] : memref<768000xf32>
          %sum94 = math.fma %xv94, %wv94, %sum93 : f32
          %xi95 = arith.addi %x_step, %column95 : index
          %wi95 = arith.addi %w_step, %column95 : index
          %xv95 = memref.load %x[%xi95] : memref<7680xf32>
          %wv95 = memref.load %w[%wi95] : memref<768000xf32>
          %sum95 = math.fma %xv95, %wv95, %sum94 : f32
          %first23 = arith.cmpi eq, %column92, %zero : index
          %bsel23 = arith.select %first23, %bv, %initial : f32
          %xi96 = arith.addi %x_step, %column96 : index
          %wi96 = arith.addi %w_step, %column96 : index
          %xv96 = memref.load %x[%xi96] : memref<7680xf32>
          %wv96 = memref.load %w[%wi96] : memref<768000xf32>
          %sum96 = math.fma %xv96, %wv96, %acc24 : f32
          %xi97 = arith.addi %x_step, %column97 : index
          %wi97 = arith.addi %w_step, %column97 : index
          %xv97 = memref.load %x[%xi97] : memref<7680xf32>
          %wv97 = memref.load %w[%wi97] : memref<768000xf32>
          %sum97 = math.fma %xv97, %wv97, %sum96 : f32
          %xi98 = arith.addi %x_step, %column98 : index
          %wi98 = arith.addi %w_step, %column98 : index
          %xv98 = memref.load %x[%xi98] : memref<7680xf32>
          %wv98 = memref.load %w[%wi98] : memref<768000xf32>
          %sum98 = math.fma %xv98, %wv98, %sum97 : f32
          %xi99 = arith.addi %x_step, %column99 : index
          %wi99 = arith.addi %w_step, %column99 : index
          %xv99 = memref.load %x[%xi99] : memref<7680xf32>
          %wv99 = memref.load %w[%wi99] : memref<768000xf32>
          %sum99 = math.fma %xv99, %wv99, %sum98 : f32
          %first24 = arith.cmpi eq, %column96, %zero : index
          %bsel24 = arith.select %first24, %bv, %initial : f32
          %xi100 = arith.addi %x_step, %column100 : index
          %wi100 = arith.addi %w_step, %column100 : index
          %xv100 = memref.load %x[%xi100] : memref<7680xf32>
          %wv100 = memref.load %w[%wi100] : memref<768000xf32>
          %sum100 = math.fma %xv100, %wv100, %acc25 : f32
          %xi101 = arith.addi %x_step, %column101 : index
          %wi101 = arith.addi %w_step, %column101 : index
          %xv101 = memref.load %x[%xi101] : memref<7680xf32>
          %wv101 = memref.load %w[%wi101] : memref<768000xf32>
          %sum101 = math.fma %xv101, %wv101, %sum100 : f32
          %xi102 = arith.addi %x_step, %column102 : index
          %wi102 = arith.addi %w_step, %column102 : index
          %xv102 = memref.load %x[%xi102] : memref<7680xf32>
          %wv102 = memref.load %w[%wi102] : memref<768000xf32>
          %sum102 = math.fma %xv102, %wv102, %sum101 : f32
          %xi103 = arith.addi %x_step, %column103 : index
          %wi103 = arith.addi %w_step, %column103 : index
          %xv103 = memref.load %x[%xi103] : memref<7680xf32>
          %wv103 = memref.load %w[%wi103] : memref<768000xf32>
          %sum103 = math.fma %xv103, %wv103, %sum102 : f32
          %first25 = arith.cmpi eq, %column100, %zero : index
          %bsel25 = arith.select %first25, %bv, %initial : f32
          %xi104 = arith.addi %x_step, %column104 : index
          %wi104 = arith.addi %w_step, %column104 : index
          %xv104 = memref.load %x[%xi104] : memref<7680xf32>
          %wv104 = memref.load %w[%wi104] : memref<768000xf32>
          %sum104 = math.fma %xv104, %wv104, %acc26 : f32
          %xi105 = arith.addi %x_step, %column105 : index
          %wi105 = arith.addi %w_step, %column105 : index
          %xv105 = memref.load %x[%xi105] : memref<7680xf32>
          %wv105 = memref.load %w[%wi105] : memref<768000xf32>
          %sum105 = math.fma %xv105, %wv105, %sum104 : f32
          %xi106 = arith.addi %x_step, %column106 : index
          %wi106 = arith.addi %w_step, %column106 : index
          %xv106 = memref.load %x[%xi106] : memref<7680xf32>
          %wv106 = memref.load %w[%wi106] : memref<768000xf32>
          %sum106 = math.fma %xv106, %wv106, %sum105 : f32
          %xi107 = arith.addi %x_step, %column107 : index
          %wi107 = arith.addi %w_step, %column107 : index
          %xv107 = memref.load %x[%xi107] : memref<7680xf32>
          %wv107 = memref.load %w[%wi107] : memref<768000xf32>
          %sum107 = math.fma %xv107, %wv107, %sum106 : f32
          %first26 = arith.cmpi eq, %column104, %zero : index
          %bsel26 = arith.select %first26, %bv, %initial : f32
          %xi108 = arith.addi %x_step, %column108 : index
          %wi108 = arith.addi %w_step, %column108 : index
          %xv108 = memref.load %x[%xi108] : memref<7680xf32>
          %wv108 = memref.load %w[%wi108] : memref<768000xf32>
          %sum108 = math.fma %xv108, %wv108, %acc27 : f32
          %xi109 = arith.addi %x_step, %column109 : index
          %wi109 = arith.addi %w_step, %column109 : index
          %xv109 = memref.load %x[%xi109] : memref<7680xf32>
          %wv109 = memref.load %w[%wi109] : memref<768000xf32>
          %sum109 = math.fma %xv109, %wv109, %sum108 : f32
          %xi110 = arith.addi %x_step, %column110 : index
          %wi110 = arith.addi %w_step, %column110 : index
          %xv110 = memref.load %x[%xi110] : memref<7680xf32>
          %wv110 = memref.load %w[%wi110] : memref<768000xf32>
          %sum110 = math.fma %xv110, %wv110, %sum109 : f32
          %xi111 = arith.addi %x_step, %column111 : index
          %wi111 = arith.addi %w_step, %column111 : index
          %xv111 = memref.load %x[%xi111] : memref<7680xf32>
          %wv111 = memref.load %w[%wi111] : memref<768000xf32>
          %sum111 = math.fma %xv111, %wv111, %sum110 : f32
          %first27 = arith.cmpi eq, %column108, %zero : index
          %bsel27 = arith.select %first27, %bv, %initial : f32
          %xi112 = arith.addi %x_step, %column112 : index
          %wi112 = arith.addi %w_step, %column112 : index
          %xv112 = memref.load %x[%xi112] : memref<7680xf32>
          %wv112 = memref.load %w[%wi112] : memref<768000xf32>
          %sum112 = math.fma %xv112, %wv112, %acc28 : f32
          %xi113 = arith.addi %x_step, %column113 : index
          %wi113 = arith.addi %w_step, %column113 : index
          %xv113 = memref.load %x[%xi113] : memref<7680xf32>
          %wv113 = memref.load %w[%wi113] : memref<768000xf32>
          %sum113 = math.fma %xv113, %wv113, %sum112 : f32
          %xi114 = arith.addi %x_step, %column114 : index
          %wi114 = arith.addi %w_step, %column114 : index
          %xv114 = memref.load %x[%xi114] : memref<7680xf32>
          %wv114 = memref.load %w[%wi114] : memref<768000xf32>
          %sum114 = math.fma %xv114, %wv114, %sum113 : f32
          %xi115 = arith.addi %x_step, %column115 : index
          %wi115 = arith.addi %w_step, %column115 : index
          %xv115 = memref.load %x[%xi115] : memref<7680xf32>
          %wv115 = memref.load %w[%wi115] : memref<768000xf32>
          %sum115 = math.fma %xv115, %wv115, %sum114 : f32
          %first28 = arith.cmpi eq, %column112, %zero : index
          %bsel28 = arith.select %first28, %bv, %initial : f32
          %xi116 = arith.addi %x_step, %column116 : index
          %wi116 = arith.addi %w_step, %column116 : index
          %xv116 = memref.load %x[%xi116] : memref<7680xf32>
          %wv116 = memref.load %w[%wi116] : memref<768000xf32>
          %sum116 = math.fma %xv116, %wv116, %acc29 : f32
          %xi117 = arith.addi %x_step, %column117 : index
          %wi117 = arith.addi %w_step, %column117 : index
          %xv117 = memref.load %x[%xi117] : memref<7680xf32>
          %wv117 = memref.load %w[%wi117] : memref<768000xf32>
          %sum117 = math.fma %xv117, %wv117, %sum116 : f32
          %xi118 = arith.addi %x_step, %column118 : index
          %wi118 = arith.addi %w_step, %column118 : index
          %xv118 = memref.load %x[%xi118] : memref<7680xf32>
          %wv118 = memref.load %w[%wi118] : memref<768000xf32>
          %sum118 = math.fma %xv118, %wv118, %sum117 : f32
          %xi119 = arith.addi %x_step, %column119 : index
          %wi119 = arith.addi %w_step, %column119 : index
          %xv119 = memref.load %x[%xi119] : memref<7680xf32>
          %wv119 = memref.load %w[%wi119] : memref<768000xf32>
          %sum119 = math.fma %xv119, %wv119, %sum118 : f32
          %first29 = arith.cmpi eq, %column116, %zero : index
          %bsel29 = arith.select %first29, %bv, %initial : f32
          %xi120 = arith.addi %x_step, %column120 : index
          %wi120 = arith.addi %w_step, %column120 : index
          %xv120 = memref.load %x[%xi120] : memref<7680xf32>
          %wv120 = memref.load %w[%wi120] : memref<768000xf32>
          %sum120 = math.fma %xv120, %wv120, %acc30 : f32
          %xi121 = arith.addi %x_step, %column121 : index
          %wi121 = arith.addi %w_step, %column121 : index
          %xv121 = memref.load %x[%xi121] : memref<7680xf32>
          %wv121 = memref.load %w[%wi121] : memref<768000xf32>
          %sum121 = math.fma %xv121, %wv121, %sum120 : f32
          %xi122 = arith.addi %x_step, %column122 : index
          %wi122 = arith.addi %w_step, %column122 : index
          %xv122 = memref.load %x[%xi122] : memref<7680xf32>
          %wv122 = memref.load %w[%wi122] : memref<768000xf32>
          %sum122 = math.fma %xv122, %wv122, %sum121 : f32
          %xi123 = arith.addi %x_step, %column123 : index
          %wi123 = arith.addi %w_step, %column123 : index
          %xv123 = memref.load %x[%xi123] : memref<7680xf32>
          %wv123 = memref.load %w[%wi123] : memref<768000xf32>
          %sum123 = math.fma %xv123, %wv123, %sum122 : f32
          %first30 = arith.cmpi eq, %column120, %zero : index
          %bsel30 = arith.select %first30, %bv, %initial : f32
          %xi124 = arith.addi %x_step, %column124 : index
          %wi124 = arith.addi %w_step, %column124 : index
          %xv124 = memref.load %x[%xi124] : memref<7680xf32>
          %wv124 = memref.load %w[%wi124] : memref<768000xf32>
          %sum124 = math.fma %xv124, %wv124, %acc31 : f32
          %xi125 = arith.addi %x_step, %column125 : index
          %wi125 = arith.addi %w_step, %column125 : index
          %xv125 = memref.load %x[%xi125] : memref<7680xf32>
          %wv125 = memref.load %w[%wi125] : memref<768000xf32>
          %sum125 = math.fma %xv125, %wv125, %sum124 : f32
          %xi126 = arith.addi %x_step, %column126 : index
          %wi126 = arith.addi %w_step, %column126 : index
          %xv126 = memref.load %x[%xi126] : memref<7680xf32>
          %wv126 = memref.load %w[%wi126] : memref<768000xf32>
          %sum126 = math.fma %xv126, %wv126, %sum125 : f32
          %xi127 = arith.addi %x_step, %column127 : index
          %wi127 = arith.addi %w_step, %column127 : index
          %xv127 = memref.load %x[%xi127] : memref<7680xf32>
          %wv127 = memref.load %w[%wi127] : memref<768000xf32>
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
