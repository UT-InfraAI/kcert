module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s626: memref<1505280xf32>, %s0: memref<9408xf32>, %s316: memref<1xi64>, %s319: memref<1xi64>, %s322: memref<1xi64>, %s325: memref<1xi64>, %s328: memref<1xi64>, %s331: memref<1xi64>, %s334: memref<1xi64>, %s337: memref<1xi64>, %s340: memref<1xi64>, %s343: memref<1xi64>, %s346: memref<1xi64>, %s349: memref<1xi64>, %s352: memref<1xi64>, %s355: memref<1xi64>, %s358: memref<1xi64>, %s361: memref<1xi64>, %s364: memref<1xi64>, %s367: memref<1xi64>, %s370: memref<1xi64>, %s373: memref<1xi64>, %s376: memref<1xi64>, %s379: memref<1xi64>, %s382: memref<1xi64>, %s385: memref<1xi64>, %s388: memref<1xi64>, %s391: memref<1xi64>, %s394: memref<1xi64>, %s397: memref<1xi64>, %s400: memref<1xi64>, %s403: memref<1xi64>, %s406: memref<1xi64>, %s409: memref<1xi64>, %s412: memref<1xi64>, %s415: memref<1xi64>, %s418: memref<1xi64>, %s421: memref<1xi64>, %s424: memref<1xi64>, %s427: memref<1xi64>, %s430: memref<1xi64>, %s433: memref<1xi64>, %s436: memref<1xi64>, %s439: memref<1xi64>, %s442: memref<1xi64>, %s445: memref<1xi64>, %s448: memref<1xi64>, %s451: memref<1xi64>, %s454: memref<1xi64>, %s457: memref<1xi64>, %s460: memref<1xi64>, %s463: memref<1xi64>, %s466: memref<1xi64>, %s469: memref<1xi64>, %s472: memref<1xi64>, %s475: memref<1xi64>, %s478: memref<1xi64>, %s481: memref<1xi64>, %s484: memref<1xi64>, %s487: memref<1xi64>, %s490: memref<1xi64>, %s493: memref<1xi64>, %s496: memref<1xi64>, %s499: memref<1xi64>, %s502: memref<1xi64>, %s505: memref<1xi64>, %s508: memref<1xi64>, %s511: memref<1xi64>, %s514: memref<1xi64>, %s517: memref<1xi64>, %s520: memref<1xi64>, %s523: memref<1xi64>, %s526: memref<1xi64>, %s529: memref<1xi64>, %s532: memref<1xi64>, %s535: memref<1xi64>, %s538: memref<1xi64>, %s541: memref<1xi64>, %s544: memref<1xi64>, %s547: memref<1xi64>, %s550: memref<1xi64>, %s553: memref<1xi64>, %s556: memref<1xi64>, %s559: memref<1xi64>, %s562: memref<1xi64>, %s565: memref<1xi64>, %s568: memref<1xi64>, %s571: memref<1xi64>, %s574: memref<1xi64>, %s577: memref<1xi64>, %s580: memref<1xi64>, %s583: memref<1xi64>, %s586: memref<1xi64>, %s589: memref<1xi64>, %s592: memref<1xi64>, %s595: memref<1xi64>, %s598: memref<1xi64>, %s601: memref<1xi64>, %s604: memref<1xi64>, %s607: memref<1xi64>, %s610: memref<1xi64>, %s613: memref<1xi64>, %s616: memref<1xi64>, %s619: memref<1xi64>, %s622: memref<1xi64>, %s625: memref<1xi64>, %s314: memref<64xf32>, %s315: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %ws_nhwc_s632_v1: memref<2007040xf32>, %s3: memref<4096xf32>, %s317: memref<64xf32>, %s318: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %ws_nchw_s636_v2: memref<2007040xf32>, %s6: memref<36864xf32>, %s320: memref<64xf32>, %s321: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %ws_nhwc_s641_v3: memref<2007040xf32>, %s9: memref<16384xf32>, %s323: memref<256xf32>, %s324: memref<256xf32>, %s10: memref<256xf32>, %s11: memref<256xf32>, %s646: memref<8028160xf32>, %s12: memref<16384xf32>, %s326: memref<256xf32>, %s327: memref<256xf32>, %s13: memref<256xf32>, %s14: memref<256xf32>, %s15: memref<16384xf32>, %s329: memref<64xf32>, %s330: memref<64xf32>, %s16: memref<64xf32>, %s17: memref<64xf32>, %ws_nchw_s656_v4: memref<2007040xf32>, %s18: memref<36864xf32>, %s332: memref<64xf32>, %s333: memref<64xf32>, %s19: memref<64xf32>, %s20: memref<64xf32>, %ws_nhwc_s661_v5: memref<2007040xf32>, %s21: memref<16384xf32>, %s335: memref<256xf32>, %s336: memref<256xf32>, %s22: memref<256xf32>, %s23: memref<256xf32>, %s666: memref<8028160xf32>, %s24: memref<16384xf32>, %s338: memref<64xf32>, %s339: memref<64xf32>, %s25: memref<64xf32>, %s26: memref<64xf32>, %ws_nchw_s671_v6: memref<2007040xf32>, %s27: memref<36864xf32>, %s341: memref<64xf32>, %s342: memref<64xf32>, %s28: memref<64xf32>, %s29: memref<64xf32>, %ws_nhwc_s676_v7: memref<2007040xf32>, %s30: memref<16384xf32>, %s344: memref<256xf32>, %s345: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %s681: memref<8028160xf32>, %s33: memref<32768xf32>, %s347: memref<128xf32>, %s348: memref<128xf32>, %s34: memref<128xf32>, %s35: memref<128xf32>, %ws_conv_nhwc_col_9142272_s52: memref<9142272xf32>, %s36: memref<147456xf32>, %ws_conv_nhwc_krsc_147456_s52: memref<147456xf32>, %s350: memref<128xf32>, %s351: memref<128xf32>, %s37: memref<128xf32>, %s38: memref<128xf32>, %s691: memref<1003520xf32>, %s39: memref<65536xf32>, %s353: memref<512xf32>, %s354: memref<512xf32>, %s40: memref<512xf32>, %s41: memref<512xf32>, %s696: memref<4014080xf32>, %ws_conv_nhwc_col_2007040_s59: memref<2007040xf32>, %s42: memref<131072xf32>, %s356: memref<512xf32>, %s357: memref<512xf32>, %s43: memref<512xf32>, %s44: memref<512xf32>, %s45: memref<65536xf32>, %s359: memref<128xf32>, %s360: memref<128xf32>, %s46: memref<128xf32>, %s47: memref<128xf32>, %ws_nchw_s706_v8: memref<1003520xf32>, %s48: memref<147456xf32>, %s362: memref<128xf32>, %s363: memref<128xf32>, %s49: memref<128xf32>, %s50: memref<128xf32>, %ws_nhwc_s711_v9: memref<1003520xf32>, %s51: memref<65536xf32>, %s365: memref<512xf32>, %s366: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s716: memref<4014080xf32>, %s54: memref<65536xf32>, %s368: memref<128xf32>, %s369: memref<128xf32>, %s55: memref<128xf32>, %s56: memref<128xf32>, %ws_nchw_s721_v10: memref<1003520xf32>, %s57: memref<147456xf32>, %s371: memref<128xf32>, %s372: memref<128xf32>, %s58: memref<128xf32>, %s59: memref<128xf32>, %ws_nhwc_s726_v11: memref<1003520xf32>, %s60: memref<65536xf32>, %s374: memref<512xf32>, %s375: memref<512xf32>, %s61: memref<512xf32>, %s62: memref<512xf32>, %s731: memref<4014080xf32>, %s63: memref<65536xf32>, %s377: memref<128xf32>, %s378: memref<128xf32>, %s64: memref<128xf32>, %s65: memref<128xf32>, %ws_nchw_s736_v12: memref<1003520xf32>, %s66: memref<147456xf32>, %s380: memref<128xf32>, %s381: memref<128xf32>, %s67: memref<128xf32>, %s68: memref<128xf32>, %ws_nhwc_s741_v13: memref<1003520xf32>, %s69: memref<65536xf32>, %s383: memref<512xf32>, %s384: memref<512xf32>, %s70: memref<512xf32>, %s71: memref<512xf32>, %s746: memref<4014080xf32>, %s72: memref<131072xf32>, %s386: memref<256xf32>, %s387: memref<256xf32>, %s73: memref<256xf32>, %s74: memref<256xf32>, %ws_conv_nhwc_col_4718592_s107: memref<4718592xf32>, %s75: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s107: memref<589824xf32>, %s389: memref<256xf32>, %s390: memref<256xf32>, %s76: memref<256xf32>, %s77: memref<256xf32>, %s756: memref<501760xf32>, %s78: memref<262144xf32>, %s392: memref<1024xf32>, %s393: memref<1024xf32>, %s79: memref<1024xf32>, %s80: memref<1024xf32>, %s761: memref<2007040xf32>, %ws_conv_nhwc_col_1003520_s114: memref<1003520xf32>, %s81: memref<524288xf32>, %s395: memref<1024xf32>, %s396: memref<1024xf32>, %s82: memref<1024xf32>, %s83: memref<1024xf32>, %s84: memref<262144xf32>, %s398: memref<256xf32>, %s399: memref<256xf32>, %s85: memref<256xf32>, %s86: memref<256xf32>, %ws_conv_nhwc_col_4718592_s123: memref<4718592xf32>, %s87: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s123: memref<589824xf32>, %s401: memref<256xf32>, %s402: memref<256xf32>, %s88: memref<256xf32>, %s89: memref<256xf32>, %s776: memref<501760xf32>, %s90: memref<262144xf32>, %s404: memref<1024xf32>, %s405: memref<1024xf32>, %s91: memref<1024xf32>, %s92: memref<1024xf32>, %s781: memref<2007040xf32>, %s93: memref<262144xf32>, %s407: memref<256xf32>, %s408: memref<256xf32>, %s94: memref<256xf32>, %s95: memref<256xf32>, %ws_conv_nhwc_col_4718592_s136: memref<4718592xf32>, %s96: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s136: memref<589824xf32>, %s410: memref<256xf32>, %s411: memref<256xf32>, %s97: memref<256xf32>, %s98: memref<256xf32>, %s791: memref<501760xf32>, %s99: memref<262144xf32>, %s413: memref<1024xf32>, %s414: memref<1024xf32>, %s100: memref<1024xf32>, %s101: memref<1024xf32>, %s796: memref<2007040xf32>, %s102: memref<262144xf32>, %s416: memref<256xf32>, %s417: memref<256xf32>, %s103: memref<256xf32>, %s104: memref<256xf32>, %ws_conv_nhwc_col_4718592_s149: memref<4718592xf32>, %s105: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s149: memref<589824xf32>, %s419: memref<256xf32>, %s420: memref<256xf32>, %s106: memref<256xf32>, %s107: memref<256xf32>, %s806: memref<501760xf32>, %s108: memref<262144xf32>, %s422: memref<1024xf32>, %s423: memref<1024xf32>, %s109: memref<1024xf32>, %s110: memref<1024xf32>, %s811: memref<2007040xf32>, %s111: memref<262144xf32>, %s425: memref<256xf32>, %s426: memref<256xf32>, %s112: memref<256xf32>, %s113: memref<256xf32>, %ws_conv_nhwc_col_4718592_s162: memref<4718592xf32>, %s114: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s162: memref<589824xf32>, %s428: memref<256xf32>, %s429: memref<256xf32>, %s115: memref<256xf32>, %s116: memref<256xf32>, %s821: memref<501760xf32>, %s117: memref<262144xf32>, %s431: memref<1024xf32>, %s432: memref<1024xf32>, %s118: memref<1024xf32>, %s119: memref<1024xf32>, %s826: memref<2007040xf32>, %s120: memref<262144xf32>, %s434: memref<256xf32>, %s435: memref<256xf32>, %s121: memref<256xf32>, %s122: memref<256xf32>, %ws_conv_nhwc_col_4718592_s175: memref<4718592xf32>, %s123: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s175: memref<589824xf32>, %s437: memref<256xf32>, %s438: memref<256xf32>, %s124: memref<256xf32>, %s125: memref<256xf32>, %s836: memref<501760xf32>, %s126: memref<262144xf32>, %s440: memref<1024xf32>, %s441: memref<1024xf32>, %s127: memref<1024xf32>, %s128: memref<1024xf32>, %s841: memref<2007040xf32>, %s129: memref<262144xf32>, %s443: memref<256xf32>, %s444: memref<256xf32>, %s130: memref<256xf32>, %s131: memref<256xf32>, %ws_conv_nhwc_col_4718592_s188: memref<4718592xf32>, %s132: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s188: memref<589824xf32>, %s446: memref<256xf32>, %s447: memref<256xf32>, %s133: memref<256xf32>, %s134: memref<256xf32>, %s851: memref<501760xf32>, %s135: memref<262144xf32>, %s449: memref<1024xf32>, %s450: memref<1024xf32>, %s136: memref<1024xf32>, %s137: memref<1024xf32>, %s856: memref<2007040xf32>, %s138: memref<262144xf32>, %s452: memref<256xf32>, %s453: memref<256xf32>, %s139: memref<256xf32>, %s140: memref<256xf32>, %ws_conv_nhwc_col_4718592_s201: memref<4718592xf32>, %s141: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s201: memref<589824xf32>, %s455: memref<256xf32>, %s456: memref<256xf32>, %s142: memref<256xf32>, %s143: memref<256xf32>, %s866: memref<501760xf32>, %s144: memref<262144xf32>, %s458: memref<1024xf32>, %s459: memref<1024xf32>, %s145: memref<1024xf32>, %s146: memref<1024xf32>, %s871: memref<2007040xf32>, %s147: memref<262144xf32>, %s461: memref<256xf32>, %s462: memref<256xf32>, %s148: memref<256xf32>, %s149: memref<256xf32>, %ws_conv_nhwc_col_4718592_s214: memref<4718592xf32>, %s150: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s214: memref<589824xf32>, %s464: memref<256xf32>, %s465: memref<256xf32>, %s151: memref<256xf32>, %s152: memref<256xf32>, %s881: memref<501760xf32>, %s153: memref<262144xf32>, %s467: memref<1024xf32>, %s468: memref<1024xf32>, %s154: memref<1024xf32>, %s155: memref<1024xf32>, %s886: memref<2007040xf32>, %s156: memref<262144xf32>, %s470: memref<256xf32>, %s471: memref<256xf32>, %s157: memref<256xf32>, %s158: memref<256xf32>, %ws_conv_nhwc_col_4718592_s227: memref<4718592xf32>, %s159: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s227: memref<589824xf32>, %s473: memref<256xf32>, %s474: memref<256xf32>, %s160: memref<256xf32>, %s161: memref<256xf32>, %s896: memref<501760xf32>, %s162: memref<262144xf32>, %s476: memref<1024xf32>, %s477: memref<1024xf32>, %s163: memref<1024xf32>, %s164: memref<1024xf32>, %s901: memref<2007040xf32>, %s165: memref<262144xf32>, %s479: memref<256xf32>, %s480: memref<256xf32>, %s166: memref<256xf32>, %s167: memref<256xf32>, %ws_conv_nhwc_col_4718592_s240: memref<4718592xf32>, %s168: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s240: memref<589824xf32>, %s482: memref<256xf32>, %s483: memref<256xf32>, %s169: memref<256xf32>, %s170: memref<256xf32>, %s911: memref<501760xf32>, %s171: memref<262144xf32>, %s485: memref<1024xf32>, %s486: memref<1024xf32>, %s172: memref<1024xf32>, %s173: memref<1024xf32>, %s916: memref<2007040xf32>, %s174: memref<262144xf32>, %s488: memref<256xf32>, %s489: memref<256xf32>, %s175: memref<256xf32>, %s176: memref<256xf32>, %ws_conv_nhwc_col_4718592_s253: memref<4718592xf32>, %s177: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s253: memref<589824xf32>, %s491: memref<256xf32>, %s492: memref<256xf32>, %s178: memref<256xf32>, %s179: memref<256xf32>, %s926: memref<501760xf32>, %s180: memref<262144xf32>, %s494: memref<1024xf32>, %s495: memref<1024xf32>, %s181: memref<1024xf32>, %s182: memref<1024xf32>, %s931: memref<2007040xf32>, %s183: memref<262144xf32>, %s497: memref<256xf32>, %s498: memref<256xf32>, %s184: memref<256xf32>, %s185: memref<256xf32>, %ws_conv_nhwc_col_4718592_s266: memref<4718592xf32>, %s186: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s266: memref<589824xf32>, %s500: memref<256xf32>, %s501: memref<256xf32>, %s187: memref<256xf32>, %s188: memref<256xf32>, %s941: memref<501760xf32>, %s189: memref<262144xf32>, %s503: memref<1024xf32>, %s504: memref<1024xf32>, %s190: memref<1024xf32>, %s191: memref<1024xf32>, %s946: memref<2007040xf32>, %s192: memref<262144xf32>, %s506: memref<256xf32>, %s507: memref<256xf32>, %s193: memref<256xf32>, %s194: memref<256xf32>, %ws_conv_nhwc_col_4718592_s279: memref<4718592xf32>, %s195: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s279: memref<589824xf32>, %s509: memref<256xf32>, %s510: memref<256xf32>, %s196: memref<256xf32>, %s197: memref<256xf32>, %s956: memref<501760xf32>, %s198: memref<262144xf32>, %s512: memref<1024xf32>, %s513: memref<1024xf32>, %s199: memref<1024xf32>, %s200: memref<1024xf32>, %s961: memref<2007040xf32>, %s201: memref<262144xf32>, %s515: memref<256xf32>, %s516: memref<256xf32>, %s202: memref<256xf32>, %s203: memref<256xf32>, %ws_conv_nhwc_col_4718592_s292: memref<4718592xf32>, %s204: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s292: memref<589824xf32>, %s518: memref<256xf32>, %s519: memref<256xf32>, %s205: memref<256xf32>, %s206: memref<256xf32>, %s971: memref<501760xf32>, %s207: memref<262144xf32>, %s521: memref<1024xf32>, %s522: memref<1024xf32>, %s208: memref<1024xf32>, %s209: memref<1024xf32>, %s976: memref<2007040xf32>, %s210: memref<262144xf32>, %s524: memref<256xf32>, %s525: memref<256xf32>, %s211: memref<256xf32>, %s212: memref<256xf32>, %ws_conv_nhwc_col_4718592_s305: memref<4718592xf32>, %s213: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s305: memref<589824xf32>, %s527: memref<256xf32>, %s528: memref<256xf32>, %s214: memref<256xf32>, %s215: memref<256xf32>, %s986: memref<501760xf32>, %s216: memref<262144xf32>, %s530: memref<1024xf32>, %s531: memref<1024xf32>, %s217: memref<1024xf32>, %s218: memref<1024xf32>, %s991: memref<2007040xf32>, %s219: memref<262144xf32>, %s533: memref<256xf32>, %s534: memref<256xf32>, %s220: memref<256xf32>, %s221: memref<256xf32>, %ws_conv_nhwc_col_4718592_s318: memref<4718592xf32>, %s222: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s318: memref<589824xf32>, %s536: memref<256xf32>, %s537: memref<256xf32>, %s223: memref<256xf32>, %s224: memref<256xf32>, %s1001: memref<501760xf32>, %s225: memref<262144xf32>, %s539: memref<1024xf32>, %s540: memref<1024xf32>, %s226: memref<1024xf32>, %s227: memref<1024xf32>, %s1006: memref<2007040xf32>, %s228: memref<262144xf32>, %s542: memref<256xf32>, %s543: memref<256xf32>, %s229: memref<256xf32>, %s230: memref<256xf32>, %ws_conv_nhwc_col_4718592_s331: memref<4718592xf32>, %s231: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s331: memref<589824xf32>, %s545: memref<256xf32>, %s546: memref<256xf32>, %s232: memref<256xf32>, %s233: memref<256xf32>, %s1016: memref<501760xf32>, %s234: memref<262144xf32>, %s548: memref<1024xf32>, %s549: memref<1024xf32>, %s235: memref<1024xf32>, %s236: memref<1024xf32>, %s1021: memref<2007040xf32>, %s237: memref<262144xf32>, %s551: memref<256xf32>, %s552: memref<256xf32>, %s238: memref<256xf32>, %s239: memref<256xf32>, %ws_conv_nhwc_col_4718592_s344: memref<4718592xf32>, %s240: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s344: memref<589824xf32>, %s554: memref<256xf32>, %s555: memref<256xf32>, %s241: memref<256xf32>, %s242: memref<256xf32>, %s1031: memref<501760xf32>, %s243: memref<262144xf32>, %s557: memref<1024xf32>, %s558: memref<1024xf32>, %s244: memref<1024xf32>, %s245: memref<1024xf32>, %s1036: memref<2007040xf32>, %s246: memref<262144xf32>, %s560: memref<256xf32>, %s561: memref<256xf32>, %s247: memref<256xf32>, %s248: memref<256xf32>, %ws_conv_nhwc_col_4718592_s357: memref<4718592xf32>, %s249: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s357: memref<589824xf32>, %s563: memref<256xf32>, %s564: memref<256xf32>, %s250: memref<256xf32>, %s251: memref<256xf32>, %s1046: memref<501760xf32>, %s252: memref<262144xf32>, %s566: memref<1024xf32>, %s567: memref<1024xf32>, %s253: memref<1024xf32>, %s254: memref<1024xf32>, %s1051: memref<2007040xf32>, %s255: memref<262144xf32>, %s569: memref<256xf32>, %s570: memref<256xf32>, %s256: memref<256xf32>, %s257: memref<256xf32>, %ws_conv_nhwc_col_4718592_s370: memref<4718592xf32>, %s258: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s370: memref<589824xf32>, %s572: memref<256xf32>, %s573: memref<256xf32>, %s259: memref<256xf32>, %s260: memref<256xf32>, %s1061: memref<501760xf32>, %s261: memref<262144xf32>, %s575: memref<1024xf32>, %s576: memref<1024xf32>, %s262: memref<1024xf32>, %s263: memref<1024xf32>, %s1066: memref<2007040xf32>, %s264: memref<262144xf32>, %s578: memref<256xf32>, %s579: memref<256xf32>, %s265: memref<256xf32>, %s266: memref<256xf32>, %ws_conv_nhwc_col_4718592_s383: memref<4718592xf32>, %s267: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s383: memref<589824xf32>, %s581: memref<256xf32>, %s582: memref<256xf32>, %s268: memref<256xf32>, %s269: memref<256xf32>, %s1076: memref<501760xf32>, %s270: memref<262144xf32>, %s584: memref<1024xf32>, %s585: memref<1024xf32>, %s271: memref<1024xf32>, %s272: memref<1024xf32>, %s1081: memref<2007040xf32>, %s273: memref<262144xf32>, %s587: memref<256xf32>, %s588: memref<256xf32>, %s274: memref<256xf32>, %s275: memref<256xf32>, %ws_conv_nhwc_col_4718592_s396: memref<4718592xf32>, %s276: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s396: memref<589824xf32>, %s590: memref<256xf32>, %s591: memref<256xf32>, %s277: memref<256xf32>, %s278: memref<256xf32>, %s1091: memref<501760xf32>, %s279: memref<262144xf32>, %s593: memref<1024xf32>, %s594: memref<1024xf32>, %s280: memref<1024xf32>, %s281: memref<1024xf32>, %s1096: memref<2007040xf32>, %s282: memref<524288xf32>, %s596: memref<512xf32>, %s597: memref<512xf32>, %s283: memref<512xf32>, %s284: memref<512xf32>, %ws_conv_nhwc_col_2359296_s409: memref<2359296xf32>, %s285: memref<2359296xf32>, %ws_conv_nhwc_krsc_2359296_s409: memref<2359296xf32>, %s599: memref<512xf32>, %s600: memref<512xf32>, %s286: memref<512xf32>, %s287: memref<512xf32>, %s1106: memref<250880xf32>, %s288: memref<1048576xf32>, %s602: memref<2048xf32>, %s603: memref<2048xf32>, %s289: memref<2048xf32>, %s290: memref<2048xf32>, %s1111: memref<1003520xf32>, %ws_conv_nhwc_col_524288_s416: memref<524288xf32>, %s291: memref<2097152xf32>, %s605: memref<2048xf32>, %s606: memref<2048xf32>, %s292: memref<2048xf32>, %s293: memref<2048xf32>, %s294: memref<1048576xf32>, %s608: memref<512xf32>, %s609: memref<512xf32>, %s295: memref<512xf32>, %s296: memref<512xf32>, %ws_conv_nhwc_col_2359296_s425: memref<2359296xf32>, %s297: memref<2359296xf32>, %ws_conv_nhwc_krsc_2359296_s425: memref<2359296xf32>, %s611: memref<512xf32>, %s612: memref<512xf32>, %s298: memref<512xf32>, %s299: memref<512xf32>, %s1126: memref<250880xf32>, %s300: memref<1048576xf32>, %s614: memref<2048xf32>, %s615: memref<2048xf32>, %s301: memref<2048xf32>, %s302: memref<2048xf32>, %s1131: memref<1003520xf32>, %s303: memref<1048576xf32>, %s617: memref<512xf32>, %s618: memref<512xf32>, %s304: memref<512xf32>, %s305: memref<512xf32>, %ws_conv_nhwc_col_2359296_s438: memref<2359296xf32>, %s306: memref<2359296xf32>, %ws_conv_nhwc_krsc_2359296_s438: memref<2359296xf32>, %s620: memref<512xf32>, %s621: memref<512xf32>, %s307: memref<512xf32>, %s308: memref<512xf32>, %s1141: memref<250880xf32>, %s309: memref<1048576xf32>, %s623: memref<2048xf32>, %s624: memref<2048xf32>, %s310: memref<2048xf32>, %s311: memref<2048xf32>, %s312: memref<2048000xf32>, %s313: memref<1000xf32>, %s1150: memref<10000xf32>) {
    %c640 = arith.constant 640 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c8028160 = arith.constant 8028160 : index
    %c31360 = arith.constant 31360 : index
    %c224 = arith.constant 224 : index
    %c2007040 = arith.constant 2007040 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c4014080 = arith.constant 4014080 : index
    %c9142272 = arith.constant 9142272 : index
    %c147456 = arith.constant 147456 : index
    %c15872 = arith.constant 15872 : index
    %c576 = arith.constant 576 : index
    %c1003520 = arith.constant 1003520 : index
    %c160 = arith.constant 160 : index
    %c7840 = arith.constant 7840 : index
    %c512 = arith.constant 512 : index
    %c1280 = arith.constant 1280 : index
    %c4718592 = arith.constant 4718592 : index
    %c589824 = arith.constant 589824 : index
    %c8192 = arith.constant 8192 : index
    %c501760 = arith.constant 501760 : index
    %c1960 = arith.constant 1960 : index
    %c1024 = arith.constant 1024 : index
    %c3920 = arith.constant 3920 : index
    %c2359296 = arith.constant 2359296 : index
    %c4096 = arith.constant 4096 : index
    %c250880 = arith.constant 250880 : index
    %c490 = arith.constant 490 : index
    %c2048 = arith.constant 2048 : index
    %c524288 = arith.constant 524288 : index
    %c10 = arith.constant 10 : index
    %s627 = memref.alloc() : memref<8028160xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s630 = memref.alloc() : memref<64xf32>
    %s631 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s629 = memref.alloc() : memref<8028160xf32>
    %s632 = memref.alloc() : memref<2007040xf32>
    %s634 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s7 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s7 = memref.alloc() : memref<14336xf32>
    %s637 = memref.alloc() : memref<64xf32>
    %s638 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s636 = memref.alloc() : memref<2007040xf32>
    %s639 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s11 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s11 = memref.alloc() : memref<14336xf32>
    %s642 = memref.alloc() : memref<64xf32>
    %s643 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s11 = memref.alloc() : memref<64xf32>
    %s641 = memref.alloc() : memref<2007040xf32>
    %s644 = memref.alloc() : memref<8028160xf32>
    %s647 = memref.alloc() : memref<256xf32>
    %s648 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s15 = memref.alloc() : memref<256xf32>
    %s649 = memref.alloc() : memref<8028160xf32>
    %s652 = memref.alloc() : memref<256xf32>
    %s653 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s18 = memref.alloc() : memref<256xf32>
    %s654 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s23 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s23 = memref.alloc() : memref<14336xf32>
    %s657 = memref.alloc() : memref<64xf32>
    %s658 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s23 = memref.alloc() : memref<64xf32>
    %s656 = memref.alloc() : memref<2007040xf32>
    %s659 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s27 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s27 = memref.alloc() : memref<14336xf32>
    %s662 = memref.alloc() : memref<64xf32>
    %s663 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s27 = memref.alloc() : memref<64xf32>
    %s661 = memref.alloc() : memref<2007040xf32>
    %s664 = memref.alloc() : memref<8028160xf32>
    %s667 = memref.alloc() : memref<256xf32>
    %s668 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s31 = memref.alloc() : memref<256xf32>
    %s669 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s36 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s36 = memref.alloc() : memref<14336xf32>
    %s672 = memref.alloc() : memref<64xf32>
    %s673 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s36 = memref.alloc() : memref<64xf32>
    %s671 = memref.alloc() : memref<2007040xf32>
    %s674 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s40 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s40 = memref.alloc() : memref<14336xf32>
    %s677 = memref.alloc() : memref<64xf32>
    %s678 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s40 = memref.alloc() : memref<64xf32>
    %s676 = memref.alloc() : memref<2007040xf32>
    %s679 = memref.alloc() : memref<8028160xf32>
    %s682 = memref.alloc() : memref<256xf32>
    %s683 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s44 = memref.alloc() : memref<256xf32>
    %s684 = memref.alloc() : memref<4014080xf32>
    %ws_bn_28672_a_s49 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s49 = memref.alloc() : memref<28672xf32>
    %s687 = memref.alloc() : memref<128xf32>
    %s688 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s49 = memref.alloc() : memref<128xf32>
    %s686 = memref.alloc() : memref<4014080xf32>
    %ws_conv_nhwc_part_2031616_s52 = memref.alloc() : memref<2031616xf32>
    %s689 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s53 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s53 = memref.alloc() : memref<20480xf32>
    %s692 = memref.alloc() : memref<128xf32>
    %s693 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s53 = memref.alloc() : memref<128xf32>
    %s694 = memref.alloc() : memref<4014080xf32>
    %s697 = memref.alloc() : memref<512xf32>
    %s698 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s57 = memref.alloc() : memref<512xf32>
    %s699 = memref.alloc() : memref<4014080xf32>
    %s702 = memref.alloc() : memref<512xf32>
    %s703 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s60 = memref.alloc() : memref<512xf32>
    %s704 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s65 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s65 = memref.alloc() : memref<20480xf32>
    %s707 = memref.alloc() : memref<128xf32>
    %s708 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s65 = memref.alloc() : memref<128xf32>
    %s706 = memref.alloc() : memref<1003520xf32>
    %s709 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s69 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s69 = memref.alloc() : memref<20480xf32>
    %s712 = memref.alloc() : memref<128xf32>
    %s713 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s69 = memref.alloc() : memref<128xf32>
    %s711 = memref.alloc() : memref<1003520xf32>
    %s714 = memref.alloc() : memref<4014080xf32>
    %s717 = memref.alloc() : memref<512xf32>
    %s718 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s73 = memref.alloc() : memref<512xf32>
    %s719 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s78 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s78 = memref.alloc() : memref<20480xf32>
    %s722 = memref.alloc() : memref<128xf32>
    %s723 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s78 = memref.alloc() : memref<128xf32>
    %s721 = memref.alloc() : memref<1003520xf32>
    %s724 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s82 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s82 = memref.alloc() : memref<20480xf32>
    %s727 = memref.alloc() : memref<128xf32>
    %s728 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s82 = memref.alloc() : memref<128xf32>
    %s726 = memref.alloc() : memref<1003520xf32>
    %s729 = memref.alloc() : memref<4014080xf32>
    %s732 = memref.alloc() : memref<512xf32>
    %s733 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s86 = memref.alloc() : memref<512xf32>
    %s734 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s91 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s91 = memref.alloc() : memref<20480xf32>
    %s737 = memref.alloc() : memref<128xf32>
    %s738 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s91 = memref.alloc() : memref<128xf32>
    %s736 = memref.alloc() : memref<1003520xf32>
    %s739 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s95 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s95 = memref.alloc() : memref<20480xf32>
    %s742 = memref.alloc() : memref<128xf32>
    %s743 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s95 = memref.alloc() : memref<128xf32>
    %s741 = memref.alloc() : memref<1003520xf32>
    %s744 = memref.alloc() : memref<4014080xf32>
    %s747 = memref.alloc() : memref<512xf32>
    %s748 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s99 = memref.alloc() : memref<512xf32>
    %s749 = memref.alloc() : memref<2007040xf32>
    %s752 = memref.alloc() : memref<256xf32>
    %s753 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s104 = memref.alloc() : memref<256xf32>
    %s751 = memref.alloc() : memref<2007040xf32>
    %ws_conv_nhwc_part_2097152_s107 = memref.alloc() : memref<2097152xf32>
    %s754 = memref.alloc() : memref<501760xf32>
    %s757 = memref.alloc() : memref<256xf32>
    %s758 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s108 = memref.alloc() : memref<256xf32>
    %s759 = memref.alloc() : memref<2007040xf32>
    %s762 = memref.alloc() : memref<1024xf32>
    %s763 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s112 = memref.alloc() : memref<1024xf32>
    %s764 = memref.alloc() : memref<2007040xf32>
    %s767 = memref.alloc() : memref<1024xf32>
    %s768 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s115 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s119 = memref.alloc() : memref<1003520xf32>
    %s769 = memref.alloc() : memref<501760xf32>
    %s772 = memref.alloc() : memref<256xf32>
    %s773 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s120 = memref.alloc() : memref<256xf32>
    %s771 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s123 = memref.alloc() : memref<2097152xf32>
    %s774 = memref.alloc() : memref<501760xf32>
    %s777 = memref.alloc() : memref<256xf32>
    %s778 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s124 = memref.alloc() : memref<256xf32>
    %s779 = memref.alloc() : memref<2007040xf32>
    %s782 = memref.alloc() : memref<1024xf32>
    %s783 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s128 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s132 = memref.alloc() : memref<1003520xf32>
    %s784 = memref.alloc() : memref<501760xf32>
    %s787 = memref.alloc() : memref<256xf32>
    %s788 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s133 = memref.alloc() : memref<256xf32>
    %s786 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s136 = memref.alloc() : memref<2097152xf32>
    %s789 = memref.alloc() : memref<501760xf32>
    %s792 = memref.alloc() : memref<256xf32>
    %s793 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s137 = memref.alloc() : memref<256xf32>
    %s794 = memref.alloc() : memref<2007040xf32>
    %s797 = memref.alloc() : memref<1024xf32>
    %s798 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s141 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s145 = memref.alloc() : memref<1003520xf32>
    %s799 = memref.alloc() : memref<501760xf32>
    %s802 = memref.alloc() : memref<256xf32>
    %s803 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s146 = memref.alloc() : memref<256xf32>
    %s801 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s149 = memref.alloc() : memref<2097152xf32>
    %s804 = memref.alloc() : memref<501760xf32>
    %s807 = memref.alloc() : memref<256xf32>
    %s808 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s150 = memref.alloc() : memref<256xf32>
    %s809 = memref.alloc() : memref<2007040xf32>
    %s812 = memref.alloc() : memref<1024xf32>
    %s813 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s154 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s158 = memref.alloc() : memref<1003520xf32>
    %s814 = memref.alloc() : memref<501760xf32>
    %s817 = memref.alloc() : memref<256xf32>
    %s818 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s159 = memref.alloc() : memref<256xf32>
    %s816 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s162 = memref.alloc() : memref<2097152xf32>
    %s819 = memref.alloc() : memref<501760xf32>
    %s822 = memref.alloc() : memref<256xf32>
    %s823 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s163 = memref.alloc() : memref<256xf32>
    %s824 = memref.alloc() : memref<2007040xf32>
    %s827 = memref.alloc() : memref<1024xf32>
    %s828 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s167 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s171 = memref.alloc() : memref<1003520xf32>
    %s829 = memref.alloc() : memref<501760xf32>
    %s832 = memref.alloc() : memref<256xf32>
    %s833 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s172 = memref.alloc() : memref<256xf32>
    %s831 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s175 = memref.alloc() : memref<2097152xf32>
    %s834 = memref.alloc() : memref<501760xf32>
    %s837 = memref.alloc() : memref<256xf32>
    %s838 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s176 = memref.alloc() : memref<256xf32>
    %s839 = memref.alloc() : memref<2007040xf32>
    %s842 = memref.alloc() : memref<1024xf32>
    %s843 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s180 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s184 = memref.alloc() : memref<1003520xf32>
    %s844 = memref.alloc() : memref<501760xf32>
    %s847 = memref.alloc() : memref<256xf32>
    %s848 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s185 = memref.alloc() : memref<256xf32>
    %s846 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s188 = memref.alloc() : memref<2097152xf32>
    %s849 = memref.alloc() : memref<501760xf32>
    %s852 = memref.alloc() : memref<256xf32>
    %s853 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s189 = memref.alloc() : memref<256xf32>
    %s854 = memref.alloc() : memref<2007040xf32>
    %s857 = memref.alloc() : memref<1024xf32>
    %s858 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s193 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s197 = memref.alloc() : memref<1003520xf32>
    %s859 = memref.alloc() : memref<501760xf32>
    %s862 = memref.alloc() : memref<256xf32>
    %s863 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s198 = memref.alloc() : memref<256xf32>
    %s861 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s201 = memref.alloc() : memref<2097152xf32>
    %s864 = memref.alloc() : memref<501760xf32>
    %s867 = memref.alloc() : memref<256xf32>
    %s868 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s202 = memref.alloc() : memref<256xf32>
    %s869 = memref.alloc() : memref<2007040xf32>
    %s872 = memref.alloc() : memref<1024xf32>
    %s873 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s206 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s210 = memref.alloc() : memref<1003520xf32>
    %s874 = memref.alloc() : memref<501760xf32>
    %s877 = memref.alloc() : memref<256xf32>
    %s878 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s211 = memref.alloc() : memref<256xf32>
    %s876 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s214 = memref.alloc() : memref<2097152xf32>
    %s879 = memref.alloc() : memref<501760xf32>
    %s882 = memref.alloc() : memref<256xf32>
    %s883 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s215 = memref.alloc() : memref<256xf32>
    %s884 = memref.alloc() : memref<2007040xf32>
    %s887 = memref.alloc() : memref<1024xf32>
    %s888 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s219 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s223 = memref.alloc() : memref<1003520xf32>
    %s889 = memref.alloc() : memref<501760xf32>
    %s892 = memref.alloc() : memref<256xf32>
    %s893 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s224 = memref.alloc() : memref<256xf32>
    %s891 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s227 = memref.alloc() : memref<2097152xf32>
    %s894 = memref.alloc() : memref<501760xf32>
    %s897 = memref.alloc() : memref<256xf32>
    %s898 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s228 = memref.alloc() : memref<256xf32>
    %s899 = memref.alloc() : memref<2007040xf32>
    %s902 = memref.alloc() : memref<1024xf32>
    %s903 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s232 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s236 = memref.alloc() : memref<1003520xf32>
    %s904 = memref.alloc() : memref<501760xf32>
    %s907 = memref.alloc() : memref<256xf32>
    %s908 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s237 = memref.alloc() : memref<256xf32>
    %s906 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s240 = memref.alloc() : memref<2097152xf32>
    %s909 = memref.alloc() : memref<501760xf32>
    %s912 = memref.alloc() : memref<256xf32>
    %s913 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s241 = memref.alloc() : memref<256xf32>
    %s914 = memref.alloc() : memref<2007040xf32>
    %s917 = memref.alloc() : memref<1024xf32>
    %s918 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s245 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s249 = memref.alloc() : memref<1003520xf32>
    %s919 = memref.alloc() : memref<501760xf32>
    %s922 = memref.alloc() : memref<256xf32>
    %s923 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s250 = memref.alloc() : memref<256xf32>
    %s921 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s253 = memref.alloc() : memref<2097152xf32>
    %s924 = memref.alloc() : memref<501760xf32>
    %s927 = memref.alloc() : memref<256xf32>
    %s928 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s254 = memref.alloc() : memref<256xf32>
    %s929 = memref.alloc() : memref<2007040xf32>
    %s932 = memref.alloc() : memref<1024xf32>
    %s933 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s258 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s262 = memref.alloc() : memref<1003520xf32>
    %s934 = memref.alloc() : memref<501760xf32>
    %s937 = memref.alloc() : memref<256xf32>
    %s938 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s263 = memref.alloc() : memref<256xf32>
    %s936 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s266 = memref.alloc() : memref<2097152xf32>
    %s939 = memref.alloc() : memref<501760xf32>
    %s942 = memref.alloc() : memref<256xf32>
    %s943 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s267 = memref.alloc() : memref<256xf32>
    %s944 = memref.alloc() : memref<2007040xf32>
    %s947 = memref.alloc() : memref<1024xf32>
    %s948 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s271 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s275 = memref.alloc() : memref<1003520xf32>
    %s949 = memref.alloc() : memref<501760xf32>
    %s952 = memref.alloc() : memref<256xf32>
    %s953 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s276 = memref.alloc() : memref<256xf32>
    %s951 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s279 = memref.alloc() : memref<2097152xf32>
    %s954 = memref.alloc() : memref<501760xf32>
    %s957 = memref.alloc() : memref<256xf32>
    %s958 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s280 = memref.alloc() : memref<256xf32>
    %s959 = memref.alloc() : memref<2007040xf32>
    %s962 = memref.alloc() : memref<1024xf32>
    %s963 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s284 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s288 = memref.alloc() : memref<1003520xf32>
    %s964 = memref.alloc() : memref<501760xf32>
    %s967 = memref.alloc() : memref<256xf32>
    %s968 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s289 = memref.alloc() : memref<256xf32>
    %s966 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s292 = memref.alloc() : memref<2097152xf32>
    %s969 = memref.alloc() : memref<501760xf32>
    %s972 = memref.alloc() : memref<256xf32>
    %s973 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s293 = memref.alloc() : memref<256xf32>
    %s974 = memref.alloc() : memref<2007040xf32>
    %s977 = memref.alloc() : memref<1024xf32>
    %s978 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s297 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s301 = memref.alloc() : memref<1003520xf32>
    %s979 = memref.alloc() : memref<501760xf32>
    %s982 = memref.alloc() : memref<256xf32>
    %s983 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s302 = memref.alloc() : memref<256xf32>
    %s981 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s305 = memref.alloc() : memref<2097152xf32>
    %s984 = memref.alloc() : memref<501760xf32>
    %s987 = memref.alloc() : memref<256xf32>
    %s988 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s306 = memref.alloc() : memref<256xf32>
    %s989 = memref.alloc() : memref<2007040xf32>
    %s992 = memref.alloc() : memref<1024xf32>
    %s993 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s310 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s314 = memref.alloc() : memref<1003520xf32>
    %s994 = memref.alloc() : memref<501760xf32>
    %s997 = memref.alloc() : memref<256xf32>
    %s998 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s315 = memref.alloc() : memref<256xf32>
    %s996 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s318 = memref.alloc() : memref<2097152xf32>
    %s999 = memref.alloc() : memref<501760xf32>
    %s1002 = memref.alloc() : memref<256xf32>
    %s1003 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s319 = memref.alloc() : memref<256xf32>
    %s1004 = memref.alloc() : memref<2007040xf32>
    %s1007 = memref.alloc() : memref<1024xf32>
    %s1008 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s323 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s327 = memref.alloc() : memref<1003520xf32>
    %s1009 = memref.alloc() : memref<501760xf32>
    %s1012 = memref.alloc() : memref<256xf32>
    %s1013 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s328 = memref.alloc() : memref<256xf32>
    %s1011 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s331 = memref.alloc() : memref<2097152xf32>
    %s1014 = memref.alloc() : memref<501760xf32>
    %s1017 = memref.alloc() : memref<256xf32>
    %s1018 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s332 = memref.alloc() : memref<256xf32>
    %s1019 = memref.alloc() : memref<2007040xf32>
    %s1022 = memref.alloc() : memref<1024xf32>
    %s1023 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s336 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s340 = memref.alloc() : memref<1003520xf32>
    %s1024 = memref.alloc() : memref<501760xf32>
    %s1027 = memref.alloc() : memref<256xf32>
    %s1028 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s341 = memref.alloc() : memref<256xf32>
    %s1026 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s344 = memref.alloc() : memref<2097152xf32>
    %s1029 = memref.alloc() : memref<501760xf32>
    %s1032 = memref.alloc() : memref<256xf32>
    %s1033 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s345 = memref.alloc() : memref<256xf32>
    %s1034 = memref.alloc() : memref<2007040xf32>
    %s1037 = memref.alloc() : memref<1024xf32>
    %s1038 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s349 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s353 = memref.alloc() : memref<1003520xf32>
    %s1039 = memref.alloc() : memref<501760xf32>
    %s1042 = memref.alloc() : memref<256xf32>
    %s1043 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s354 = memref.alloc() : memref<256xf32>
    %s1041 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s357 = memref.alloc() : memref<2097152xf32>
    %s1044 = memref.alloc() : memref<501760xf32>
    %s1047 = memref.alloc() : memref<256xf32>
    %s1048 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s358 = memref.alloc() : memref<256xf32>
    %s1049 = memref.alloc() : memref<2007040xf32>
    %s1052 = memref.alloc() : memref<1024xf32>
    %s1053 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s362 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s366 = memref.alloc() : memref<1003520xf32>
    %s1054 = memref.alloc() : memref<501760xf32>
    %s1057 = memref.alloc() : memref<256xf32>
    %s1058 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s367 = memref.alloc() : memref<256xf32>
    %s1056 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s370 = memref.alloc() : memref<2097152xf32>
    %s1059 = memref.alloc() : memref<501760xf32>
    %s1062 = memref.alloc() : memref<256xf32>
    %s1063 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s371 = memref.alloc() : memref<256xf32>
    %s1064 = memref.alloc() : memref<2007040xf32>
    %s1067 = memref.alloc() : memref<1024xf32>
    %s1068 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s375 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s379 = memref.alloc() : memref<1003520xf32>
    %s1069 = memref.alloc() : memref<501760xf32>
    %s1072 = memref.alloc() : memref<256xf32>
    %s1073 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s380 = memref.alloc() : memref<256xf32>
    %s1071 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s383 = memref.alloc() : memref<2097152xf32>
    %s1074 = memref.alloc() : memref<501760xf32>
    %s1077 = memref.alloc() : memref<256xf32>
    %s1078 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s384 = memref.alloc() : memref<256xf32>
    %s1079 = memref.alloc() : memref<2007040xf32>
    %s1082 = memref.alloc() : memref<1024xf32>
    %s1083 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s388 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_1003520_s392 = memref.alloc() : memref<1003520xf32>
    %s1084 = memref.alloc() : memref<501760xf32>
    %s1087 = memref.alloc() : memref<256xf32>
    %s1088 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s393 = memref.alloc() : memref<256xf32>
    %s1086 = memref.alloc() : memref<501760xf32>
    %ws_conv_nhwc_part_2097152_s396 = memref.alloc() : memref<2097152xf32>
    %s1089 = memref.alloc() : memref<501760xf32>
    %s1092 = memref.alloc() : memref<256xf32>
    %s1093 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s397 = memref.alloc() : memref<256xf32>
    %s1094 = memref.alloc() : memref<2007040xf32>
    %s1097 = memref.alloc() : memref<1024xf32>
    %s1098 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s401 = memref.alloc() : memref<1024xf32>
    %ws_conv_nhwc_part_2007040_s405 = memref.alloc() : memref<2007040xf32>
    %s1099 = memref.alloc() : memref<1003520xf32>
    %s1102 = memref.alloc() : memref<512xf32>
    %s1103 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s406 = memref.alloc() : memref<512xf32>
    %s1101 = memref.alloc() : memref<1003520xf32>
    %ws_conv_nhwc_part_2097152_s409 = memref.alloc() : memref<2097152xf32>
    %s1104 = memref.alloc() : memref<250880xf32>
    %s1107 = memref.alloc() : memref<512xf32>
    %s1108 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s410 = memref.alloc() : memref<512xf32>
    %s1109 = memref.alloc() : memref<1003520xf32>
    %s1112 = memref.alloc() : memref<2048xf32>
    %s1113 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s414 = memref.alloc() : memref<2048xf32>
    %ws_conv_nhwc_part_2097152_s416 = memref.alloc() : memref<2097152xf32>
    %s1114 = memref.alloc() : memref<1003520xf32>
    %s1117 = memref.alloc() : memref<2048xf32>
    %s1118 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s417 = memref.alloc() : memref<2048xf32>
    %ws_conv_nhwc_part_1003520_s421 = memref.alloc() : memref<1003520xf32>
    %s1119 = memref.alloc() : memref<250880xf32>
    %s1122 = memref.alloc() : memref<512xf32>
    %s1123 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s422 = memref.alloc() : memref<512xf32>
    %s1121 = memref.alloc() : memref<250880xf32>
    %ws_conv_nhwc_part_2097152_s425 = memref.alloc() : memref<2097152xf32>
    %s1124 = memref.alloc() : memref<250880xf32>
    %s1127 = memref.alloc() : memref<512xf32>
    %s1128 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s426 = memref.alloc() : memref<512xf32>
    %s1129 = memref.alloc() : memref<1003520xf32>
    %s1132 = memref.alloc() : memref<2048xf32>
    %s1133 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s430 = memref.alloc() : memref<2048xf32>
    %ws_conv_nhwc_part_1003520_s434 = memref.alloc() : memref<1003520xf32>
    %s1134 = memref.alloc() : memref<250880xf32>
    %s1137 = memref.alloc() : memref<512xf32>
    %s1138 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s435 = memref.alloc() : memref<512xf32>
    %s1136 = memref.alloc() : memref<250880xf32>
    %ws_conv_nhwc_part_2097152_s438 = memref.alloc() : memref<2097152xf32>
    %s1139 = memref.alloc() : memref<250880xf32>
    %s1142 = memref.alloc() : memref<512xf32>
    %s1143 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s439 = memref.alloc() : memref<512xf32>
    %s1144 = memref.alloc() : memref<1003520xf32>
    %s1147 = memref.alloc() : memref<2048xf32>
    %s1148 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s443 = memref.alloc() : memref<2048xf32>
    %s1146 = memref.alloc() : memref<1003520xf32>
    %ws_nchw_s1146_v14 = memref.alloc() : memref<1003520xf32>
    %s1149 = memref.alloc() : memref<20480xf32>
    func.call @conv2d(%s626, %s0, %s627, %c640) {kcert.stage = "s0_nchw_conv"} : (memref<1505280xf32>, memref<9408xf32>, memref<8028160xf32>, index) -> ()
    func.call @tensor_op(%s316, %s319, %s322, %s325, %s328, %s331, %s334, %s337, %s340, %s343, %s346, %s349, %s352, %s355, %s358, %s361, %s364, %s367, %s370, %s373, %s376, %s379, %s382, %s385, %s388, %s391, %s394, %s397, %s400, %s403, %s406, %s409, %s412, %s415, %s418, %s421, %s424, %s427, %s430, %s433, %s436, %s439, %s442, %s445, %s448, %s451, %s454, %s457, %s460, %s463, %s466, %s469, %s472, %s475, %s478, %s481, %s484, %s487, %s490, %s493, %s496, %s499, %s502, %s505, %s508, %s511, %s514, %s517, %s520, %s523, %s526, %s529, %s532, %s535, %s538, %s541, %s544, %s547, %s550, %s553, %s556, %s559, %s562, %s565, %s568, %s571, %s574, %s577, %s580, %s583, %s586, %s589, %s592, %s595, %s598, %s601, %s604, %s607, %s610, %s613, %s616, %s619, %s622, %s625, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s627, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<8028160xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s627, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s630, %s631, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<8028160xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s314, %s315, %s630, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s627, %s630, %s631, %s1, %s2, %s629, %c8028160) {kcert.stage = "s3_archived_bn_apply"} : (memref<8028160xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<8028160xf32>, index) -> ()
    func.call @pool(%s629, %s632, %c640) {kcert.stage = "s5_archived_pool"} : (memref<8028160xf32>, memref<2007040xf32>, index) -> ()
    func.call @to_nhwc(%s632, %ws_nhwc_s632_v1, %c31360) {kcert.stage = "s6_nhwc_conv_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_nhwc_s632_v1, %s3, %s634, %c31360, %c64, %c64) {kcert.stage = "s6_nhwc_conv_1"} : (memref<2007040xf32>, memref<4096xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s634, %ws_bn_14336_a_s7, %ws_bn_14336_b_s7, %c224) {kcert.stage = "s7_nhwc_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s634, %ws_bn_14336_a_s7, %ws_bn_14336_b_s7, %s637, %s638, %ws_bn_64_var_s7, %s317, %s318, %c64) {kcert.stage = "s7_nhwc_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s634, %s637, %s638, %s4, %s5, %s636, %c2007040) {kcert.stage = "s8_nhwc_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s636, %ws_nchw_s636_v2, %c2007040) {kcert.stage = "s10_archived_conv_tf32_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_0(%ws_nchw_s636_v2, %s6, %s639, %c640) {kcert.stage = "s10_archived_conv_tf32_1"} : (memref<2007040xf32>, memref<36864xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s639, %ws_bn_14336_a_s11, %ws_bn_14336_b_s11, %c64) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s639, %ws_bn_14336_a_s11, %ws_bn_14336_b_s11, %s642, %s643, %ws_bn_64_var_s11, %s320, %s321, %c64) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s639, %s642, %s643, %s7, %s8, %s641, %c2007040) {kcert.stage = "s12_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @to_nhwc(%s641, %ws_nhwc_s641_v3, %c31360) {kcert.stage = "s14_nhwc_conv_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%ws_nhwc_s641_v3, %s9, %s644, %c31360, %c256, %c64) {kcert.stage = "s14_nhwc_conv_1"} : (memref<2007040xf32>, memref<16384xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_stats(%s644, %s647, %s648, %ws_bn_256_var_s15, %s323, %s324, %c256) {kcert.stage = "s15_nhwc_bn_stats_cta"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_2(%s644, %s647, %s648, %s10, %s11, %s646, %c8028160) {kcert.stage = "s16_nhwc_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%ws_nhwc_s632_v1, %s12, %s649, %c31360, %c256, %c64) {kcert.stage = "s17_nhwc_conv"} : (memref<2007040xf32>, memref<16384xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_stats(%s649, %s652, %s653, %ws_bn_256_var_s18, %s326, %s327, %c256) {kcert.stage = "s18_nhwc_bn_stats_cta"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_3(%s649, %s652, %s653, %s13, %s14, %s646, %c8028160) {kcert.stage = "s19_nhwc_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%s646, %s15, %s654, %c31360, %c64, %c256) {kcert.stage = "s22_nhwc_conv"} : (memref<8028160xf32>, memref<16384xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s654, %ws_bn_14336_a_s23, %ws_bn_14336_b_s23, %c224) {kcert.stage = "s23_nhwc_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s654, %ws_bn_14336_a_s23, %ws_bn_14336_b_s23, %s657, %s658, %ws_bn_64_var_s23, %s329, %s330, %c64) {kcert.stage = "s23_nhwc_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s654, %s657, %s658, %s16, %s17, %s656, %c2007040) {kcert.stage = "s24_nhwc_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s656, %ws_nchw_s656_v4, %c2007040) {kcert.stage = "s26_archived_conv_tf32_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_0(%ws_nchw_s656_v4, %s18, %s659, %c640) {kcert.stage = "s26_archived_conv_tf32_1"} : (memref<2007040xf32>, memref<36864xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s659, %ws_bn_14336_a_s27, %ws_bn_14336_b_s27, %c64) {kcert.stage = "s27_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s659, %ws_bn_14336_a_s27, %ws_bn_14336_b_s27, %s662, %s663, %ws_bn_64_var_s27, %s332, %s333, %c64) {kcert.stage = "s27_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s659, %s662, %s663, %s19, %s20, %s661, %c2007040) {kcert.stage = "s28_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @to_nhwc(%s661, %ws_nhwc_s661_v5, %c31360) {kcert.stage = "s30_nhwc_conv_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%ws_nhwc_s661_v5, %s21, %s664, %c31360, %c256, %c64) {kcert.stage = "s30_nhwc_conv_1"} : (memref<2007040xf32>, memref<16384xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_stats(%s664, %s667, %s668, %ws_bn_256_var_s31, %s335, %s336, %c256) {kcert.stage = "s31_nhwc_bn_stats_cta"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s664, %s667, %s668, %s22, %s23, %s646, %s666, %c8028160) {kcert.stage = "s32_nhwc_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%s666, %s24, %s669, %c31360, %c64, %c256) {kcert.stage = "s35_nhwc_conv"} : (memref<8028160xf32>, memref<16384xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s669, %ws_bn_14336_a_s36, %ws_bn_14336_b_s36, %c224) {kcert.stage = "s36_nhwc_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s669, %ws_bn_14336_a_s36, %ws_bn_14336_b_s36, %s672, %s673, %ws_bn_64_var_s36, %s338, %s339, %c64) {kcert.stage = "s36_nhwc_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s669, %s672, %s673, %s25, %s26, %s671, %c2007040) {kcert.stage = "s37_nhwc_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s671, %ws_nchw_s671_v6, %c2007040) {kcert.stage = "s39_archived_conv_tf32_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_0(%ws_nchw_s671_v6, %s27, %s674, %c640) {kcert.stage = "s39_archived_conv_tf32_1"} : (memref<2007040xf32>, memref<36864xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s674, %ws_bn_14336_a_s40, %ws_bn_14336_b_s40, %c64) {kcert.stage = "s40_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s674, %ws_bn_14336_a_s40, %ws_bn_14336_b_s40, %s677, %s678, %ws_bn_64_var_s40, %s341, %s342, %c64) {kcert.stage = "s40_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s674, %s677, %s678, %s28, %s29, %s676, %c2007040) {kcert.stage = "s41_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @to_nhwc(%s676, %ws_nhwc_s676_v7, %c31360) {kcert.stage = "s43_nhwc_conv_0"} : (memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%ws_nhwc_s676_v7, %s30, %s679, %c31360, %c256, %c64) {kcert.stage = "s43_nhwc_conv_1"} : (memref<2007040xf32>, memref<16384xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_stats(%s679, %s682, %s683, %ws_bn_256_var_s44, %s344, %s345, %c256) {kcert.stage = "s44_nhwc_bn_stats_cta"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_4(%s679, %s682, %s683, %s31, %s32, %s666, %s681, %c8028160) {kcert.stage = "s45_nhwc_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv_nhwc_gemm_2(%s681, %s33, %s684, %c31360, %c128, %c256) {kcert.stage = "s48_nhwc_conv"} : (memref<8028160xf32>, memref<32768xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s684, %ws_bn_28672_a_s49, %ws_bn_28672_b_s49, %c224) {kcert.stage = "s49_nhwc_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s684, %ws_bn_28672_a_s49, %ws_bn_28672_b_s49, %s687, %s688, %ws_bn_128_var_s49, %s347, %s348, %c128) {kcert.stage = "s49_nhwc_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s684, %s687, %s688, %s34, %s35, %s686, %c4014080) {kcert.stage = "s50_nhwc_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @nhwc_im2col(%s686, %ws_conv_nhwc_col_9142272_s52, %c9142272) {kcert.stage = "s52_nhwc_conv_0"} : (memref<4014080xf32>, memref<9142272xf32>, index) -> ()
    func.call @conv_krsc(%s36, %ws_conv_nhwc_krsc_147456_s52, %c147456) {kcert.stage = "s52_nhwc_conv_1"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @split_partials(%ws_conv_nhwc_col_9142272_s52, %ws_conv_nhwc_krsc_147456_s52, %ws_conv_nhwc_part_2031616_s52, %c15872, %c128, %c576) {kcert.stage = "s52_nhwc_conv_2"} : (memref<9142272xf32>, memref<147456xf32>, memref<2031616xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_2031616_s52, %s689, %c1003520) {kcert.stage = "s52_nhwc_conv_3"} : (memref<2031616xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s689, %ws_bn_20480_a_s53, %ws_bn_20480_b_s53, %c160) {kcert.stage = "s53_nhwc_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s689, %ws_bn_20480_a_s53, %ws_bn_20480_b_s53, %s692, %s693, %ws_bn_128_var_s53, %s350, %s351, %c128) {kcert.stage = "s53_nhwc_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_6(%s689, %s692, %s693, %s37, %s38, %s691, %c1003520) {kcert.stage = "s54_nhwc_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%s691, %s39, %s694, %c7840, %c512, %c128) {kcert.stage = "s56_nhwc_conv"} : (memref<1003520xf32>, memref<65536xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_stats_0(%s694, %s697, %s698, %ws_bn_512_var_s57, %s353, %s354, %c512) {kcert.stage = "s57_nhwc_bn_stats_cta"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_7(%s694, %s697, %s698, %s40, %s41, %s696, %c4014080) {kcert.stage = "s58_nhwc_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, index) -> ()
    func.call @nhwc_im2col_0(%s681, %ws_conv_nhwc_col_2007040_s59, %c2007040) {kcert.stage = "s59_nhwc_conv_0"} : (memref<8028160xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_nhwc_gemm_4(%ws_conv_nhwc_col_2007040_s59, %s42, %s699, %c7840, %c512, %c256) {kcert.stage = "s59_nhwc_conv_1"} : (memref<2007040xf32>, memref<131072xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_stats_0(%s699, %s702, %s703, %ws_bn_512_var_s60, %s356, %s357, %c512) {kcert.stage = "s60_nhwc_bn_stats_cta"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_8(%s699, %s702, %s703, %s43, %s44, %s696, %c4014080) {kcert.stage = "s61_nhwc_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s696, %s45, %s704, %c7840, %c128, %c512) {kcert.stage = "s64_nhwc_conv"} : (memref<4014080xf32>, memref<65536xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s704, %ws_bn_20480_a_s65, %ws_bn_20480_b_s65, %c160) {kcert.stage = "s65_nhwc_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s704, %ws_bn_20480_a_s65, %ws_bn_20480_b_s65, %s707, %s708, %ws_bn_128_var_s65, %s359, %s360, %c128) {kcert.stage = "s65_nhwc_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_6(%s704, %s707, %s708, %s46, %s47, %s706, %c1003520) {kcert.stage = "s66_nhwc_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s706, %ws_nchw_s706_v8, %c1003520) {kcert.stage = "s68_archived_conv_tf32_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_1(%ws_nchw_s706_v8, %s48, %s709, %c1280) {kcert.stage = "s68_archived_conv_tf32_1"} : (memref<1003520xf32>, memref<147456xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s709, %ws_bn_20480_a_s69, %ws_bn_20480_b_s69, %c128) {kcert.stage = "s69_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s709, %ws_bn_20480_a_s69, %ws_bn_20480_b_s69, %s712, %s713, %ws_bn_128_var_s69, %s362, %s363, %c128) {kcert.stage = "s69_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_9(%s709, %s712, %s713, %s49, %s50, %s711, %c1003520) {kcert.stage = "s70_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @to_nhwc_0(%s711, %ws_nhwc_s711_v9, %c7840) {kcert.stage = "s72_nhwc_conv_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%ws_nhwc_s711_v9, %s51, %s714, %c7840, %c512, %c128) {kcert.stage = "s72_nhwc_conv_1"} : (memref<1003520xf32>, memref<65536xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_stats_0(%s714, %s717, %s718, %ws_bn_512_var_s73, %s365, %s366, %c512) {kcert.stage = "s73_nhwc_bn_stats_cta"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s714, %s717, %s718, %s52, %s53, %s696, %s716, %c4014080) {kcert.stage = "s74_nhwc_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s716, %s54, %s719, %c7840, %c128, %c512) {kcert.stage = "s77_nhwc_conv"} : (memref<4014080xf32>, memref<65536xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s719, %ws_bn_20480_a_s78, %ws_bn_20480_b_s78, %c160) {kcert.stage = "s78_nhwc_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s719, %ws_bn_20480_a_s78, %ws_bn_20480_b_s78, %s722, %s723, %ws_bn_128_var_s78, %s368, %s369, %c128) {kcert.stage = "s78_nhwc_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_6(%s719, %s722, %s723, %s55, %s56, %s721, %c1003520) {kcert.stage = "s79_nhwc_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s721, %ws_nchw_s721_v10, %c1003520) {kcert.stage = "s81_archived_conv_tf32_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_1(%ws_nchw_s721_v10, %s57, %s724, %c1280) {kcert.stage = "s81_archived_conv_tf32_1"} : (memref<1003520xf32>, memref<147456xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s724, %ws_bn_20480_a_s82, %ws_bn_20480_b_s82, %c128) {kcert.stage = "s82_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s724, %ws_bn_20480_a_s82, %ws_bn_20480_b_s82, %s727, %s728, %ws_bn_128_var_s82, %s371, %s372, %c128) {kcert.stage = "s82_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_9(%s724, %s727, %s728, %s58, %s59, %s726, %c1003520) {kcert.stage = "s83_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @to_nhwc_0(%s726, %ws_nhwc_s726_v11, %c7840) {kcert.stage = "s85_nhwc_conv_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%ws_nhwc_s726_v11, %s60, %s729, %c7840, %c512, %c128) {kcert.stage = "s85_nhwc_conv_1"} : (memref<1003520xf32>, memref<65536xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_stats_0(%s729, %s732, %s733, %ws_bn_512_var_s86, %s374, %s375, %c512) {kcert.stage = "s86_nhwc_bn_stats_cta"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s729, %s732, %s733, %s61, %s62, %s716, %s731, %c4014080) {kcert.stage = "s87_nhwc_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s731, %s63, %s734, %c7840, %c128, %c512) {kcert.stage = "s90_nhwc_conv"} : (memref<4014080xf32>, memref<65536xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s734, %ws_bn_20480_a_s91, %ws_bn_20480_b_s91, %c160) {kcert.stage = "s91_nhwc_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s734, %ws_bn_20480_a_s91, %ws_bn_20480_b_s91, %s737, %s738, %ws_bn_128_var_s91, %s377, %s378, %c128) {kcert.stage = "s91_nhwc_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_6(%s734, %s737, %s738, %s64, %s65, %s736, %c1003520) {kcert.stage = "s92_nhwc_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_to_nchw_0(%s736, %ws_nchw_s736_v12, %c1003520) {kcert.stage = "s94_archived_conv_tf32_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_1(%ws_nchw_s736_v12, %s66, %s739, %c1280) {kcert.stage = "s94_archived_conv_tf32_1"} : (memref<1003520xf32>, memref<147456xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s739, %ws_bn_20480_a_s95, %ws_bn_20480_b_s95, %c128) {kcert.stage = "s95_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s739, %ws_bn_20480_a_s95, %ws_bn_20480_b_s95, %s742, %s743, %ws_bn_128_var_s95, %s380, %s381, %c128) {kcert.stage = "s95_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_9(%s739, %s742, %s743, %s67, %s68, %s741, %c1003520) {kcert.stage = "s96_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @to_nhwc_0(%s741, %ws_nhwc_s741_v13, %c7840) {kcert.stage = "s98_nhwc_conv_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%ws_nhwc_s741_v13, %s69, %s744, %c7840, %c512, %c128) {kcert.stage = "s98_nhwc_conv_1"} : (memref<1003520xf32>, memref<65536xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_stats_0(%s744, %s747, %s748, %ws_bn_512_var_s99, %s383, %s384, %c512) {kcert.stage = "s99_nhwc_bn_stats_cta"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s744, %s747, %s748, %s70, %s71, %s731, %s746, %c4014080) {kcert.stage = "s100_nhwc_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_nhwc_gemm_6(%s746, %s72, %s749, %c7840, %c256, %c512) {kcert.stage = "s103_nhwc_conv"} : (memref<4014080xf32>, memref<131072xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_1(%s749, %s752, %s753, %ws_bn_256_var_s104, %s386, %s387, %c256) {kcert.stage = "s104_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_11(%s749, %s752, %s753, %s73, %s74, %s751, %c2007040) {kcert.stage = "s105_nhwc_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @nhwc_im2col_1(%s751, %ws_conv_nhwc_col_4718592_s107, %c4718592) {kcert.stage = "s107_nhwc_conv_0"} : (memref<2007040xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s75, %ws_conv_nhwc_krsc_589824_s107, %c589824) {kcert.stage = "s107_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s107, %ws_conv_nhwc_krsc_589824_s107, %ws_conv_nhwc_part_2097152_s107, %c8192, %c256, %c576) {kcert.stage = "s107_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s107, %s754, %c501760) {kcert.stage = "s107_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s754, %s757, %s758, %ws_bn_256_var_s108, %s389, %s390, %c256) {kcert.stage = "s108_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s754, %s757, %s758, %s76, %s77, %s756, %c501760) {kcert.stage = "s109_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s756, %s78, %s759, %c1960, %c1024, %c256) {kcert.stage = "s111_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s759, %s762, %s763, %ws_bn_1024_var_s112, %s392, %s393, %c1024) {kcert.stage = "s112_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s759, %s762, %s763, %s79, %s80, %s761, %c2007040) {kcert.stage = "s113_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, index) -> ()
    func.call @nhwc_im2col_2(%s746, %ws_conv_nhwc_col_1003520_s114, %c1003520) {kcert.stage = "s114_nhwc_conv_0"} : (memref<4014080xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_nhwc_gemm_8(%ws_conv_nhwc_col_1003520_s114, %s81, %s764, %c1960, %c1024, %c512) {kcert.stage = "s114_nhwc_conv_1"} : (memref<1003520xf32>, memref<524288xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s764, %s767, %s768, %ws_bn_1024_var_s115, %s395, %s396, %c1024) {kcert.stage = "s115_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_14(%s764, %s767, %s768, %s82, %s83, %s761, %c2007040) {kcert.stage = "s116_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s761, %s84, %ws_conv_nhwc_part_1003520_s119, %c3920, %c256, %c512) {kcert.stage = "s119_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s119, %s769, %c501760) {kcert.stage = "s119_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s769, %s772, %s773, %ws_bn_256_var_s120, %s398, %s399, %c256) {kcert.stage = "s120_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s769, %s772, %s773, %s85, %s86, %s771, %c501760) {kcert.stage = "s121_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s771, %ws_conv_nhwc_col_4718592_s123, %c4718592) {kcert.stage = "s123_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s87, %ws_conv_nhwc_krsc_589824_s123, %c589824) {kcert.stage = "s123_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s123, %ws_conv_nhwc_krsc_589824_s123, %ws_conv_nhwc_part_2097152_s123, %c8192, %c256, %c576) {kcert.stage = "s123_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s123, %s774, %c501760) {kcert.stage = "s123_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s774, %s777, %s778, %ws_bn_256_var_s124, %s401, %s402, %c256) {kcert.stage = "s124_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s774, %s777, %s778, %s88, %s89, %s776, %c501760) {kcert.stage = "s125_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s776, %s90, %s779, %c1960, %c1024, %c256) {kcert.stage = "s127_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s779, %s782, %s783, %ws_bn_1024_var_s128, %s404, %s405, %c1024) {kcert.stage = "s128_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s779, %s782, %s783, %s91, %s92, %s761, %s781, %c2007040) {kcert.stage = "s129_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s781, %s93, %ws_conv_nhwc_part_1003520_s132, %c3920, %c256, %c512) {kcert.stage = "s132_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s132, %s784, %c501760) {kcert.stage = "s132_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s784, %s787, %s788, %ws_bn_256_var_s133, %s407, %s408, %c256) {kcert.stage = "s133_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s784, %s787, %s788, %s94, %s95, %s786, %c501760) {kcert.stage = "s134_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s786, %ws_conv_nhwc_col_4718592_s136, %c4718592) {kcert.stage = "s136_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s96, %ws_conv_nhwc_krsc_589824_s136, %c589824) {kcert.stage = "s136_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s136, %ws_conv_nhwc_krsc_589824_s136, %ws_conv_nhwc_part_2097152_s136, %c8192, %c256, %c576) {kcert.stage = "s136_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s136, %s789, %c501760) {kcert.stage = "s136_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s789, %s792, %s793, %ws_bn_256_var_s137, %s410, %s411, %c256) {kcert.stage = "s137_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s789, %s792, %s793, %s97, %s98, %s791, %c501760) {kcert.stage = "s138_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s791, %s99, %s794, %c1960, %c1024, %c256) {kcert.stage = "s140_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s794, %s797, %s798, %ws_bn_1024_var_s141, %s413, %s414, %c1024) {kcert.stage = "s141_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s794, %s797, %s798, %s100, %s101, %s781, %s796, %c2007040) {kcert.stage = "s142_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s796, %s102, %ws_conv_nhwc_part_1003520_s145, %c3920, %c256, %c512) {kcert.stage = "s145_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s145, %s799, %c501760) {kcert.stage = "s145_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s799, %s802, %s803, %ws_bn_256_var_s146, %s416, %s417, %c256) {kcert.stage = "s146_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s799, %s802, %s803, %s103, %s104, %s801, %c501760) {kcert.stage = "s147_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s801, %ws_conv_nhwc_col_4718592_s149, %c4718592) {kcert.stage = "s149_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s105, %ws_conv_nhwc_krsc_589824_s149, %c589824) {kcert.stage = "s149_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s149, %ws_conv_nhwc_krsc_589824_s149, %ws_conv_nhwc_part_2097152_s149, %c8192, %c256, %c576) {kcert.stage = "s149_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s149, %s804, %c501760) {kcert.stage = "s149_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s804, %s807, %s808, %ws_bn_256_var_s150, %s419, %s420, %c256) {kcert.stage = "s150_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s804, %s807, %s808, %s106, %s107, %s806, %c501760) {kcert.stage = "s151_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s806, %s108, %s809, %c1960, %c1024, %c256) {kcert.stage = "s153_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s809, %s812, %s813, %ws_bn_1024_var_s154, %s422, %s423, %c1024) {kcert.stage = "s154_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s809, %s812, %s813, %s109, %s110, %s796, %s811, %c2007040) {kcert.stage = "s155_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s811, %s111, %ws_conv_nhwc_part_1003520_s158, %c3920, %c256, %c512) {kcert.stage = "s158_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s158, %s814, %c501760) {kcert.stage = "s158_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s814, %s817, %s818, %ws_bn_256_var_s159, %s425, %s426, %c256) {kcert.stage = "s159_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s814, %s817, %s818, %s112, %s113, %s816, %c501760) {kcert.stage = "s160_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s816, %ws_conv_nhwc_col_4718592_s162, %c4718592) {kcert.stage = "s162_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s114, %ws_conv_nhwc_krsc_589824_s162, %c589824) {kcert.stage = "s162_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s162, %ws_conv_nhwc_krsc_589824_s162, %ws_conv_nhwc_part_2097152_s162, %c8192, %c256, %c576) {kcert.stage = "s162_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s162, %s819, %c501760) {kcert.stage = "s162_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s819, %s822, %s823, %ws_bn_256_var_s163, %s428, %s429, %c256) {kcert.stage = "s163_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s819, %s822, %s823, %s115, %s116, %s821, %c501760) {kcert.stage = "s164_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s821, %s117, %s824, %c1960, %c1024, %c256) {kcert.stage = "s166_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s824, %s827, %s828, %ws_bn_1024_var_s167, %s431, %s432, %c1024) {kcert.stage = "s167_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s824, %s827, %s828, %s118, %s119, %s811, %s826, %c2007040) {kcert.stage = "s168_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s826, %s120, %ws_conv_nhwc_part_1003520_s171, %c3920, %c256, %c512) {kcert.stage = "s171_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s171, %s829, %c501760) {kcert.stage = "s171_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s829, %s832, %s833, %ws_bn_256_var_s172, %s434, %s435, %c256) {kcert.stage = "s172_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s829, %s832, %s833, %s121, %s122, %s831, %c501760) {kcert.stage = "s173_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s831, %ws_conv_nhwc_col_4718592_s175, %c4718592) {kcert.stage = "s175_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s123, %ws_conv_nhwc_krsc_589824_s175, %c589824) {kcert.stage = "s175_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s175, %ws_conv_nhwc_krsc_589824_s175, %ws_conv_nhwc_part_2097152_s175, %c8192, %c256, %c576) {kcert.stage = "s175_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s175, %s834, %c501760) {kcert.stage = "s175_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s834, %s837, %s838, %ws_bn_256_var_s176, %s437, %s438, %c256) {kcert.stage = "s176_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s834, %s837, %s838, %s124, %s125, %s836, %c501760) {kcert.stage = "s177_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s836, %s126, %s839, %c1960, %c1024, %c256) {kcert.stage = "s179_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s839, %s842, %s843, %ws_bn_1024_var_s180, %s440, %s441, %c1024) {kcert.stage = "s180_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s839, %s842, %s843, %s127, %s128, %s826, %s841, %c2007040) {kcert.stage = "s181_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s841, %s129, %ws_conv_nhwc_part_1003520_s184, %c3920, %c256, %c512) {kcert.stage = "s184_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s184, %s844, %c501760) {kcert.stage = "s184_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s844, %s847, %s848, %ws_bn_256_var_s185, %s443, %s444, %c256) {kcert.stage = "s185_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s844, %s847, %s848, %s130, %s131, %s846, %c501760) {kcert.stage = "s186_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s846, %ws_conv_nhwc_col_4718592_s188, %c4718592) {kcert.stage = "s188_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s132, %ws_conv_nhwc_krsc_589824_s188, %c589824) {kcert.stage = "s188_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s188, %ws_conv_nhwc_krsc_589824_s188, %ws_conv_nhwc_part_2097152_s188, %c8192, %c256, %c576) {kcert.stage = "s188_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s188, %s849, %c501760) {kcert.stage = "s188_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s849, %s852, %s853, %ws_bn_256_var_s189, %s446, %s447, %c256) {kcert.stage = "s189_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s849, %s852, %s853, %s133, %s134, %s851, %c501760) {kcert.stage = "s190_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s851, %s135, %s854, %c1960, %c1024, %c256) {kcert.stage = "s192_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s854, %s857, %s858, %ws_bn_1024_var_s193, %s449, %s450, %c1024) {kcert.stage = "s193_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s854, %s857, %s858, %s136, %s137, %s841, %s856, %c2007040) {kcert.stage = "s194_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s856, %s138, %ws_conv_nhwc_part_1003520_s197, %c3920, %c256, %c512) {kcert.stage = "s197_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s197, %s859, %c501760) {kcert.stage = "s197_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s859, %s862, %s863, %ws_bn_256_var_s198, %s452, %s453, %c256) {kcert.stage = "s198_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s859, %s862, %s863, %s139, %s140, %s861, %c501760) {kcert.stage = "s199_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s861, %ws_conv_nhwc_col_4718592_s201, %c4718592) {kcert.stage = "s201_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s141, %ws_conv_nhwc_krsc_589824_s201, %c589824) {kcert.stage = "s201_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s201, %ws_conv_nhwc_krsc_589824_s201, %ws_conv_nhwc_part_2097152_s201, %c8192, %c256, %c576) {kcert.stage = "s201_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s201, %s864, %c501760) {kcert.stage = "s201_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s864, %s867, %s868, %ws_bn_256_var_s202, %s455, %s456, %c256) {kcert.stage = "s202_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s864, %s867, %s868, %s142, %s143, %s866, %c501760) {kcert.stage = "s203_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s866, %s144, %s869, %c1960, %c1024, %c256) {kcert.stage = "s205_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s869, %s872, %s873, %ws_bn_1024_var_s206, %s458, %s459, %c1024) {kcert.stage = "s206_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s869, %s872, %s873, %s145, %s146, %s856, %s871, %c2007040) {kcert.stage = "s207_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s871, %s147, %ws_conv_nhwc_part_1003520_s210, %c3920, %c256, %c512) {kcert.stage = "s210_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s210, %s874, %c501760) {kcert.stage = "s210_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s874, %s877, %s878, %ws_bn_256_var_s211, %s461, %s462, %c256) {kcert.stage = "s211_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s874, %s877, %s878, %s148, %s149, %s876, %c501760) {kcert.stage = "s212_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s876, %ws_conv_nhwc_col_4718592_s214, %c4718592) {kcert.stage = "s214_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s150, %ws_conv_nhwc_krsc_589824_s214, %c589824) {kcert.stage = "s214_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s214, %ws_conv_nhwc_krsc_589824_s214, %ws_conv_nhwc_part_2097152_s214, %c8192, %c256, %c576) {kcert.stage = "s214_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s214, %s879, %c501760) {kcert.stage = "s214_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s879, %s882, %s883, %ws_bn_256_var_s215, %s464, %s465, %c256) {kcert.stage = "s215_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s879, %s882, %s883, %s151, %s152, %s881, %c501760) {kcert.stage = "s216_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s881, %s153, %s884, %c1960, %c1024, %c256) {kcert.stage = "s218_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s884, %s887, %s888, %ws_bn_1024_var_s219, %s467, %s468, %c1024) {kcert.stage = "s219_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s884, %s887, %s888, %s154, %s155, %s871, %s886, %c2007040) {kcert.stage = "s220_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s886, %s156, %ws_conv_nhwc_part_1003520_s223, %c3920, %c256, %c512) {kcert.stage = "s223_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s223, %s889, %c501760) {kcert.stage = "s223_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s889, %s892, %s893, %ws_bn_256_var_s224, %s470, %s471, %c256) {kcert.stage = "s224_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s889, %s892, %s893, %s157, %s158, %s891, %c501760) {kcert.stage = "s225_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s891, %ws_conv_nhwc_col_4718592_s227, %c4718592) {kcert.stage = "s227_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s159, %ws_conv_nhwc_krsc_589824_s227, %c589824) {kcert.stage = "s227_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s227, %ws_conv_nhwc_krsc_589824_s227, %ws_conv_nhwc_part_2097152_s227, %c8192, %c256, %c576) {kcert.stage = "s227_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s227, %s894, %c501760) {kcert.stage = "s227_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s894, %s897, %s898, %ws_bn_256_var_s228, %s473, %s474, %c256) {kcert.stage = "s228_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s894, %s897, %s898, %s160, %s161, %s896, %c501760) {kcert.stage = "s229_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s896, %s162, %s899, %c1960, %c1024, %c256) {kcert.stage = "s231_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s899, %s902, %s903, %ws_bn_1024_var_s232, %s476, %s477, %c1024) {kcert.stage = "s232_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s899, %s902, %s903, %s163, %s164, %s886, %s901, %c2007040) {kcert.stage = "s233_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s901, %s165, %ws_conv_nhwc_part_1003520_s236, %c3920, %c256, %c512) {kcert.stage = "s236_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s236, %s904, %c501760) {kcert.stage = "s236_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s904, %s907, %s908, %ws_bn_256_var_s237, %s479, %s480, %c256) {kcert.stage = "s237_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s904, %s907, %s908, %s166, %s167, %s906, %c501760) {kcert.stage = "s238_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s906, %ws_conv_nhwc_col_4718592_s240, %c4718592) {kcert.stage = "s240_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s168, %ws_conv_nhwc_krsc_589824_s240, %c589824) {kcert.stage = "s240_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s240, %ws_conv_nhwc_krsc_589824_s240, %ws_conv_nhwc_part_2097152_s240, %c8192, %c256, %c576) {kcert.stage = "s240_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s240, %s909, %c501760) {kcert.stage = "s240_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s909, %s912, %s913, %ws_bn_256_var_s241, %s482, %s483, %c256) {kcert.stage = "s241_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s909, %s912, %s913, %s169, %s170, %s911, %c501760) {kcert.stage = "s242_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s911, %s171, %s914, %c1960, %c1024, %c256) {kcert.stage = "s244_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s914, %s917, %s918, %ws_bn_1024_var_s245, %s485, %s486, %c1024) {kcert.stage = "s245_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s914, %s917, %s918, %s172, %s173, %s901, %s916, %c2007040) {kcert.stage = "s246_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s916, %s174, %ws_conv_nhwc_part_1003520_s249, %c3920, %c256, %c512) {kcert.stage = "s249_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s249, %s919, %c501760) {kcert.stage = "s249_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s919, %s922, %s923, %ws_bn_256_var_s250, %s488, %s489, %c256) {kcert.stage = "s250_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s919, %s922, %s923, %s175, %s176, %s921, %c501760) {kcert.stage = "s251_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s921, %ws_conv_nhwc_col_4718592_s253, %c4718592) {kcert.stage = "s253_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s177, %ws_conv_nhwc_krsc_589824_s253, %c589824) {kcert.stage = "s253_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s253, %ws_conv_nhwc_krsc_589824_s253, %ws_conv_nhwc_part_2097152_s253, %c8192, %c256, %c576) {kcert.stage = "s253_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s253, %s924, %c501760) {kcert.stage = "s253_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s924, %s927, %s928, %ws_bn_256_var_s254, %s491, %s492, %c256) {kcert.stage = "s254_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s924, %s927, %s928, %s178, %s179, %s926, %c501760) {kcert.stage = "s255_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s926, %s180, %s929, %c1960, %c1024, %c256) {kcert.stage = "s257_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s929, %s932, %s933, %ws_bn_1024_var_s258, %s494, %s495, %c1024) {kcert.stage = "s258_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s929, %s932, %s933, %s181, %s182, %s916, %s931, %c2007040) {kcert.stage = "s259_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s931, %s183, %ws_conv_nhwc_part_1003520_s262, %c3920, %c256, %c512) {kcert.stage = "s262_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s262, %s934, %c501760) {kcert.stage = "s262_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s934, %s937, %s938, %ws_bn_256_var_s263, %s497, %s498, %c256) {kcert.stage = "s263_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s934, %s937, %s938, %s184, %s185, %s936, %c501760) {kcert.stage = "s264_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s936, %ws_conv_nhwc_col_4718592_s266, %c4718592) {kcert.stage = "s266_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s186, %ws_conv_nhwc_krsc_589824_s266, %c589824) {kcert.stage = "s266_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s266, %ws_conv_nhwc_krsc_589824_s266, %ws_conv_nhwc_part_2097152_s266, %c8192, %c256, %c576) {kcert.stage = "s266_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s266, %s939, %c501760) {kcert.stage = "s266_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s939, %s942, %s943, %ws_bn_256_var_s267, %s500, %s501, %c256) {kcert.stage = "s267_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s939, %s942, %s943, %s187, %s188, %s941, %c501760) {kcert.stage = "s268_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s941, %s189, %s944, %c1960, %c1024, %c256) {kcert.stage = "s270_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s944, %s947, %s948, %ws_bn_1024_var_s271, %s503, %s504, %c1024) {kcert.stage = "s271_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s944, %s947, %s948, %s190, %s191, %s931, %s946, %c2007040) {kcert.stage = "s272_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s946, %s192, %ws_conv_nhwc_part_1003520_s275, %c3920, %c256, %c512) {kcert.stage = "s275_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s275, %s949, %c501760) {kcert.stage = "s275_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s949, %s952, %s953, %ws_bn_256_var_s276, %s506, %s507, %c256) {kcert.stage = "s276_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s949, %s952, %s953, %s193, %s194, %s951, %c501760) {kcert.stage = "s277_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s951, %ws_conv_nhwc_col_4718592_s279, %c4718592) {kcert.stage = "s279_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s195, %ws_conv_nhwc_krsc_589824_s279, %c589824) {kcert.stage = "s279_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s279, %ws_conv_nhwc_krsc_589824_s279, %ws_conv_nhwc_part_2097152_s279, %c8192, %c256, %c576) {kcert.stage = "s279_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s279, %s954, %c501760) {kcert.stage = "s279_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s954, %s957, %s958, %ws_bn_256_var_s280, %s509, %s510, %c256) {kcert.stage = "s280_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s954, %s957, %s958, %s196, %s197, %s956, %c501760) {kcert.stage = "s281_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s956, %s198, %s959, %c1960, %c1024, %c256) {kcert.stage = "s283_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s959, %s962, %s963, %ws_bn_1024_var_s284, %s512, %s513, %c1024) {kcert.stage = "s284_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s959, %s962, %s963, %s199, %s200, %s946, %s961, %c2007040) {kcert.stage = "s285_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s961, %s201, %ws_conv_nhwc_part_1003520_s288, %c3920, %c256, %c512) {kcert.stage = "s288_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s288, %s964, %c501760) {kcert.stage = "s288_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s964, %s967, %s968, %ws_bn_256_var_s289, %s515, %s516, %c256) {kcert.stage = "s289_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s964, %s967, %s968, %s202, %s203, %s966, %c501760) {kcert.stage = "s290_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s966, %ws_conv_nhwc_col_4718592_s292, %c4718592) {kcert.stage = "s292_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s204, %ws_conv_nhwc_krsc_589824_s292, %c589824) {kcert.stage = "s292_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s292, %ws_conv_nhwc_krsc_589824_s292, %ws_conv_nhwc_part_2097152_s292, %c8192, %c256, %c576) {kcert.stage = "s292_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s292, %s969, %c501760) {kcert.stage = "s292_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s969, %s972, %s973, %ws_bn_256_var_s293, %s518, %s519, %c256) {kcert.stage = "s293_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s969, %s972, %s973, %s205, %s206, %s971, %c501760) {kcert.stage = "s294_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s971, %s207, %s974, %c1960, %c1024, %c256) {kcert.stage = "s296_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s974, %s977, %s978, %ws_bn_1024_var_s297, %s521, %s522, %c1024) {kcert.stage = "s297_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s974, %s977, %s978, %s208, %s209, %s961, %s976, %c2007040) {kcert.stage = "s298_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s976, %s210, %ws_conv_nhwc_part_1003520_s301, %c3920, %c256, %c512) {kcert.stage = "s301_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s301, %s979, %c501760) {kcert.stage = "s301_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s979, %s982, %s983, %ws_bn_256_var_s302, %s524, %s525, %c256) {kcert.stage = "s302_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s979, %s982, %s983, %s211, %s212, %s981, %c501760) {kcert.stage = "s303_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s981, %ws_conv_nhwc_col_4718592_s305, %c4718592) {kcert.stage = "s305_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s213, %ws_conv_nhwc_krsc_589824_s305, %c589824) {kcert.stage = "s305_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s305, %ws_conv_nhwc_krsc_589824_s305, %ws_conv_nhwc_part_2097152_s305, %c8192, %c256, %c576) {kcert.stage = "s305_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s305, %s984, %c501760) {kcert.stage = "s305_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s984, %s987, %s988, %ws_bn_256_var_s306, %s527, %s528, %c256) {kcert.stage = "s306_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s984, %s987, %s988, %s214, %s215, %s986, %c501760) {kcert.stage = "s307_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s986, %s216, %s989, %c1960, %c1024, %c256) {kcert.stage = "s309_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s989, %s992, %s993, %ws_bn_1024_var_s310, %s530, %s531, %c1024) {kcert.stage = "s310_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s989, %s992, %s993, %s217, %s218, %s976, %s991, %c2007040) {kcert.stage = "s311_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s991, %s219, %ws_conv_nhwc_part_1003520_s314, %c3920, %c256, %c512) {kcert.stage = "s314_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s314, %s994, %c501760) {kcert.stage = "s314_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s994, %s997, %s998, %ws_bn_256_var_s315, %s533, %s534, %c256) {kcert.stage = "s315_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s994, %s997, %s998, %s220, %s221, %s996, %c501760) {kcert.stage = "s316_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s996, %ws_conv_nhwc_col_4718592_s318, %c4718592) {kcert.stage = "s318_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s222, %ws_conv_nhwc_krsc_589824_s318, %c589824) {kcert.stage = "s318_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s318, %ws_conv_nhwc_krsc_589824_s318, %ws_conv_nhwc_part_2097152_s318, %c8192, %c256, %c576) {kcert.stage = "s318_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s318, %s999, %c501760) {kcert.stage = "s318_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s999, %s1002, %s1003, %ws_bn_256_var_s319, %s536, %s537, %c256) {kcert.stage = "s319_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s999, %s1002, %s1003, %s223, %s224, %s1001, %c501760) {kcert.stage = "s320_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1001, %s225, %s1004, %c1960, %c1024, %c256) {kcert.stage = "s322_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1004, %s1007, %s1008, %ws_bn_1024_var_s323, %s539, %s540, %c1024) {kcert.stage = "s323_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1004, %s1007, %s1008, %s226, %s227, %s991, %s1006, %c2007040) {kcert.stage = "s324_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s1006, %s228, %ws_conv_nhwc_part_1003520_s327, %c3920, %c256, %c512) {kcert.stage = "s327_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s327, %s1009, %c501760) {kcert.stage = "s327_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1009, %s1012, %s1013, %ws_bn_256_var_s328, %s542, %s543, %c256) {kcert.stage = "s328_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1009, %s1012, %s1013, %s229, %s230, %s1011, %c501760) {kcert.stage = "s329_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s1011, %ws_conv_nhwc_col_4718592_s331, %c4718592) {kcert.stage = "s331_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s231, %ws_conv_nhwc_krsc_589824_s331, %c589824) {kcert.stage = "s331_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s331, %ws_conv_nhwc_krsc_589824_s331, %ws_conv_nhwc_part_2097152_s331, %c8192, %c256, %c576) {kcert.stage = "s331_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s331, %s1014, %c501760) {kcert.stage = "s331_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1014, %s1017, %s1018, %ws_bn_256_var_s332, %s545, %s546, %c256) {kcert.stage = "s332_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1014, %s1017, %s1018, %s232, %s233, %s1016, %c501760) {kcert.stage = "s333_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1016, %s234, %s1019, %c1960, %c1024, %c256) {kcert.stage = "s335_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1019, %s1022, %s1023, %ws_bn_1024_var_s336, %s548, %s549, %c1024) {kcert.stage = "s336_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1019, %s1022, %s1023, %s235, %s236, %s1006, %s1021, %c2007040) {kcert.stage = "s337_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s1021, %s237, %ws_conv_nhwc_part_1003520_s340, %c3920, %c256, %c512) {kcert.stage = "s340_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s340, %s1024, %c501760) {kcert.stage = "s340_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1024, %s1027, %s1028, %ws_bn_256_var_s341, %s551, %s552, %c256) {kcert.stage = "s341_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1024, %s1027, %s1028, %s238, %s239, %s1026, %c501760) {kcert.stage = "s342_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s1026, %ws_conv_nhwc_col_4718592_s344, %c4718592) {kcert.stage = "s344_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s240, %ws_conv_nhwc_krsc_589824_s344, %c589824) {kcert.stage = "s344_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s344, %ws_conv_nhwc_krsc_589824_s344, %ws_conv_nhwc_part_2097152_s344, %c8192, %c256, %c576) {kcert.stage = "s344_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s344, %s1029, %c501760) {kcert.stage = "s344_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1029, %s1032, %s1033, %ws_bn_256_var_s345, %s554, %s555, %c256) {kcert.stage = "s345_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1029, %s1032, %s1033, %s241, %s242, %s1031, %c501760) {kcert.stage = "s346_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1031, %s243, %s1034, %c1960, %c1024, %c256) {kcert.stage = "s348_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1034, %s1037, %s1038, %ws_bn_1024_var_s349, %s557, %s558, %c1024) {kcert.stage = "s349_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1034, %s1037, %s1038, %s244, %s245, %s1021, %s1036, %c2007040) {kcert.stage = "s350_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s1036, %s246, %ws_conv_nhwc_part_1003520_s353, %c3920, %c256, %c512) {kcert.stage = "s353_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s353, %s1039, %c501760) {kcert.stage = "s353_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1039, %s1042, %s1043, %ws_bn_256_var_s354, %s560, %s561, %c256) {kcert.stage = "s354_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1039, %s1042, %s1043, %s247, %s248, %s1041, %c501760) {kcert.stage = "s355_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s1041, %ws_conv_nhwc_col_4718592_s357, %c4718592) {kcert.stage = "s357_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s249, %ws_conv_nhwc_krsc_589824_s357, %c589824) {kcert.stage = "s357_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s357, %ws_conv_nhwc_krsc_589824_s357, %ws_conv_nhwc_part_2097152_s357, %c8192, %c256, %c576) {kcert.stage = "s357_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s357, %s1044, %c501760) {kcert.stage = "s357_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1044, %s1047, %s1048, %ws_bn_256_var_s358, %s563, %s564, %c256) {kcert.stage = "s358_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1044, %s1047, %s1048, %s250, %s251, %s1046, %c501760) {kcert.stage = "s359_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1046, %s252, %s1049, %c1960, %c1024, %c256) {kcert.stage = "s361_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1049, %s1052, %s1053, %ws_bn_1024_var_s362, %s566, %s567, %c1024) {kcert.stage = "s362_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1049, %s1052, %s1053, %s253, %s254, %s1036, %s1051, %c2007040) {kcert.stage = "s363_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s1051, %s255, %ws_conv_nhwc_part_1003520_s366, %c3920, %c256, %c512) {kcert.stage = "s366_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s366, %s1054, %c501760) {kcert.stage = "s366_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1054, %s1057, %s1058, %ws_bn_256_var_s367, %s569, %s570, %c256) {kcert.stage = "s367_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1054, %s1057, %s1058, %s256, %s257, %s1056, %c501760) {kcert.stage = "s368_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s1056, %ws_conv_nhwc_col_4718592_s370, %c4718592) {kcert.stage = "s370_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s258, %ws_conv_nhwc_krsc_589824_s370, %c589824) {kcert.stage = "s370_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s370, %ws_conv_nhwc_krsc_589824_s370, %ws_conv_nhwc_part_2097152_s370, %c8192, %c256, %c576) {kcert.stage = "s370_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s370, %s1059, %c501760) {kcert.stage = "s370_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1059, %s1062, %s1063, %ws_bn_256_var_s371, %s572, %s573, %c256) {kcert.stage = "s371_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1059, %s1062, %s1063, %s259, %s260, %s1061, %c501760) {kcert.stage = "s372_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1061, %s261, %s1064, %c1960, %c1024, %c256) {kcert.stage = "s374_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1064, %s1067, %s1068, %ws_bn_1024_var_s375, %s575, %s576, %c1024) {kcert.stage = "s375_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1064, %s1067, %s1068, %s262, %s263, %s1051, %s1066, %c2007040) {kcert.stage = "s376_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s1066, %s264, %ws_conv_nhwc_part_1003520_s379, %c3920, %c256, %c512) {kcert.stage = "s379_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s379, %s1069, %c501760) {kcert.stage = "s379_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1069, %s1072, %s1073, %ws_bn_256_var_s380, %s578, %s579, %c256) {kcert.stage = "s380_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1069, %s1072, %s1073, %s265, %s266, %s1071, %c501760) {kcert.stage = "s381_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s1071, %ws_conv_nhwc_col_4718592_s383, %c4718592) {kcert.stage = "s383_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s267, %ws_conv_nhwc_krsc_589824_s383, %c589824) {kcert.stage = "s383_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s383, %ws_conv_nhwc_krsc_589824_s383, %ws_conv_nhwc_part_2097152_s383, %c8192, %c256, %c576) {kcert.stage = "s383_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s383, %s1074, %c501760) {kcert.stage = "s383_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1074, %s1077, %s1078, %ws_bn_256_var_s384, %s581, %s582, %c256) {kcert.stage = "s384_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1074, %s1077, %s1078, %s268, %s269, %s1076, %c501760) {kcert.stage = "s385_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1076, %s270, %s1079, %c1960, %c1024, %c256) {kcert.stage = "s387_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1079, %s1082, %s1083, %ws_bn_1024_var_s388, %s584, %s585, %c1024) {kcert.stage = "s388_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1079, %s1082, %s1083, %s271, %s272, %s1066, %s1081, %c2007040) {kcert.stage = "s389_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_1(%s1081, %s273, %ws_conv_nhwc_part_1003520_s392, %c3920, %c256, %c512) {kcert.stage = "s392_nhwc_conv_0"} : (memref<2007040xf32>, memref<262144xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1003520_s392, %s1084, %c501760) {kcert.stage = "s392_nhwc_conv_1"} : (memref<1003520xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1084, %s1087, %s1088, %ws_bn_256_var_s393, %s587, %s588, %c256) {kcert.stage = "s393_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1084, %s1087, %s1088, %s274, %s275, %s1086, %c501760) {kcert.stage = "s394_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @nhwc_im2col_3(%s1086, %ws_conv_nhwc_col_4718592_s396, %c4718592) {kcert.stage = "s396_nhwc_conv_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @conv_krsc_0(%s276, %ws_conv_nhwc_krsc_589824_s396, %c589824) {kcert.stage = "s396_nhwc_conv_1"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_4718592_s396, %ws_conv_nhwc_krsc_589824_s396, %ws_conv_nhwc_part_2097152_s396, %c8192, %c256, %c576) {kcert.stage = "s396_nhwc_conv_2"} : (memref<4718592xf32>, memref<589824xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_2097152_s396, %s1089, %c501760) {kcert.stage = "s396_nhwc_conv_3"} : (memref<2097152xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_stats_2(%s1089, %s1092, %s1093, %ws_bn_256_var_s397, %s590, %s591, %c256) {kcert.stage = "s397_nhwc_bn_stats_cta"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_12(%s1089, %s1092, %s1093, %s277, %s278, %s1091, %c501760) {kcert.stage = "s398_nhwc_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%s1091, %s279, %s1094, %c1960, %c1024, %c256) {kcert.stage = "s400_nhwc_conv"} : (memref<501760xf32>, memref<262144xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_stats_3(%s1094, %s1097, %s1098, %ws_bn_1024_var_s401, %s593, %s594, %c1024) {kcert.stage = "s401_nhwc_bn_stats_cta"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_15(%s1094, %s1097, %s1098, %s280, %s281, %s1081, %s1096, %c2007040) {kcert.stage = "s402_nhwc_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @split_partials_2(%s1096, %s282, %ws_conv_nhwc_part_2007040_s405, %c3920, %c512, %c512) {kcert.stage = "s405_nhwc_conv_0"} : (memref<2007040xf32>, memref<524288xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_part_2007040_s405, %s1099, %c1003520) {kcert.stage = "s405_nhwc_conv_1"} : (memref<2007040xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_stats_4(%s1099, %s1102, %s1103, %ws_bn_512_var_s406, %s596, %s597, %c512) {kcert.stage = "s406_nhwc_bn_stats_cta"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_16(%s1099, %s1102, %s1103, %s283, %s284, %s1101, %c1003520) {kcert.stage = "s407_nhwc_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_im2col_4(%s1101, %ws_conv_nhwc_col_2359296_s409, %c2359296) {kcert.stage = "s409_nhwc_conv_0"} : (memref<1003520xf32>, memref<2359296xf32>, index) -> ()
    func.call @conv_krsc_1(%s285, %ws_conv_nhwc_krsc_2359296_s409, %c2359296) {kcert.stage = "s409_nhwc_conv_1"} : (memref<2359296xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_nhwc_col_2359296_s409, %ws_conv_nhwc_krsc_2359296_s409, %ws_conv_nhwc_part_2097152_s409, %c4096, %c512, %c576) {kcert.stage = "s409_nhwc_conv_2"} : (memref<2359296xf32>, memref<2359296xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_2097152_s409, %s1104, %c250880) {kcert.stage = "s409_nhwc_conv_3"} : (memref<2097152xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_stats_5(%s1104, %s1107, %s1108, %ws_bn_512_var_s410, %s599, %s600, %c512) {kcert.stage = "s410_nhwc_bn_stats_cta"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_17(%s1104, %s1107, %s1108, %s286, %s287, %s1106, %c250880) {kcert.stage = "s411_nhwc_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_gemm_9(%s1106, %s288, %s1109, %c490, %c2048, %c512) {kcert.stage = "s413_nhwc_conv"} : (memref<250880xf32>, memref<1048576xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_stats_6(%s1109, %s1112, %s1113, %ws_bn_2048_var_s414, %s602, %s603, %c2048) {kcert.stage = "s414_nhwc_bn_stats_cta"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_18(%s1109, %s1112, %s1113, %s289, %s290, %s1111, %c1003520) {kcert.stage = "s415_nhwc_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_im2col_5(%s1096, %ws_conv_nhwc_col_524288_s416, %c524288) {kcert.stage = "s416_nhwc_conv_0"} : (memref<2007040xf32>, memref<524288xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_nhwc_col_524288_s416, %s291, %ws_conv_nhwc_part_2097152_s416, %c1024, %c2048, %c512) {kcert.stage = "s416_nhwc_conv_1"} : (memref<524288xf32>, memref<2097152xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_part_2097152_s416, %s1114, %c1003520) {kcert.stage = "s416_nhwc_conv_2"} : (memref<2097152xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_stats_6(%s1114, %s1117, %s1118, %ws_bn_2048_var_s417, %s605, %s606, %c2048) {kcert.stage = "s417_nhwc_bn_stats_cta"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_19(%s1114, %s1117, %s1118, %s292, %s293, %s1111, %c1003520) {kcert.stage = "s418_nhwc_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, index) -> ()
    func.call @split_partials_5(%s1111, %s294, %ws_conv_nhwc_part_1003520_s421, %c1960, %c512, %c512) {kcert.stage = "s421_nhwc_conv_0"} : (memref<1003520xf32>, memref<1048576xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_1003520_s421, %s1119, %c250880) {kcert.stage = "s421_nhwc_conv_1"} : (memref<1003520xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_stats_5(%s1119, %s1122, %s1123, %ws_bn_512_var_s422, %s608, %s609, %c512) {kcert.stage = "s422_nhwc_bn_stats_cta"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_17(%s1119, %s1122, %s1123, %s295, %s296, %s1121, %c250880) {kcert.stage = "s423_nhwc_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_im2col_6(%s1121, %ws_conv_nhwc_col_2359296_s425, %c2359296) {kcert.stage = "s425_nhwc_conv_0"} : (memref<250880xf32>, memref<2359296xf32>, index) -> ()
    func.call @conv_krsc_1(%s297, %ws_conv_nhwc_krsc_2359296_s425, %c2359296) {kcert.stage = "s425_nhwc_conv_1"} : (memref<2359296xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_nhwc_col_2359296_s425, %ws_conv_nhwc_krsc_2359296_s425, %ws_conv_nhwc_part_2097152_s425, %c4096, %c512, %c576) {kcert.stage = "s425_nhwc_conv_2"} : (memref<2359296xf32>, memref<2359296xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_2097152_s425, %s1124, %c250880) {kcert.stage = "s425_nhwc_conv_3"} : (memref<2097152xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_stats_5(%s1124, %s1127, %s1128, %ws_bn_512_var_s426, %s611, %s612, %c512) {kcert.stage = "s426_nhwc_bn_stats_cta"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_17(%s1124, %s1127, %s1128, %s298, %s299, %s1126, %c250880) {kcert.stage = "s427_nhwc_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_gemm_9(%s1126, %s300, %s1129, %c490, %c2048, %c512) {kcert.stage = "s429_nhwc_conv"} : (memref<250880xf32>, memref<1048576xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_stats_6(%s1129, %s1132, %s1133, %ws_bn_2048_var_s430, %s614, %s615, %c2048) {kcert.stage = "s430_nhwc_bn_stats_cta"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_20(%s1129, %s1132, %s1133, %s301, %s302, %s1111, %s1131, %c1003520) {kcert.stage = "s431_nhwc_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @split_partials_5(%s1131, %s303, %ws_conv_nhwc_part_1003520_s434, %c1960, %c512, %c512) {kcert.stage = "s434_nhwc_conv_0"} : (memref<1003520xf32>, memref<1048576xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_1003520_s434, %s1134, %c250880) {kcert.stage = "s434_nhwc_conv_1"} : (memref<1003520xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_stats_5(%s1134, %s1137, %s1138, %ws_bn_512_var_s435, %s617, %s618, %c512) {kcert.stage = "s435_nhwc_bn_stats_cta"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_17(%s1134, %s1137, %s1138, %s304, %s305, %s1136, %c250880) {kcert.stage = "s436_nhwc_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @nhwc_im2col_6(%s1136, %ws_conv_nhwc_col_2359296_s438, %c2359296) {kcert.stage = "s438_nhwc_conv_0"} : (memref<250880xf32>, memref<2359296xf32>, index) -> ()
    func.call @conv_krsc_1(%s306, %ws_conv_nhwc_krsc_2359296_s438, %c2359296) {kcert.stage = "s438_nhwc_conv_1"} : (memref<2359296xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_nhwc_col_2359296_s438, %ws_conv_nhwc_krsc_2359296_s438, %ws_conv_nhwc_part_2097152_s438, %c4096, %c512, %c576) {kcert.stage = "s438_nhwc_conv_2"} : (memref<2359296xf32>, memref<2359296xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_2097152_s438, %s1139, %c250880) {kcert.stage = "s438_nhwc_conv_3"} : (memref<2097152xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_stats_5(%s1139, %s1142, %s1143, %ws_bn_512_var_s439, %s620, %s621, %c512) {kcert.stage = "s439_nhwc_bn_stats_cta"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_17(%s1139, %s1142, %s1143, %s307, %s308, %s1141, %c250880) {kcert.stage = "s440_nhwc_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_nhwc_gemm_9(%s1141, %s309, %s1144, %c490, %c2048, %c512) {kcert.stage = "s442_nhwc_conv"} : (memref<250880xf32>, memref<1048576xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_stats_6(%s1144, %s1147, %s1148, %ws_bn_2048_var_s443, %s623, %s624, %c2048) {kcert.stage = "s443_nhwc_bn_stats_cta"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_20(%s1144, %s1147, %s1148, %s310, %s311, %s1131, %s1146, %c1003520) {kcert.stage = "s444_nhwc_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @nhwc_to_nchw_1(%s1146, %ws_nchw_s1146_v14, %c1003520) {kcert.stage = "s447_archived_pool_0"} : (memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @pool_0(%ws_nchw_s1146_v14, %s1149, %c10) {kcert.stage = "s447_archived_pool_1"} : (memref<1003520xf32>, memref<20480xf32>, index) -> ()
    func.call @gemm_warp(%s1149, %s312, %s313, %s1150, %c10) {kcert.stage = "s448_archived_gemm_warp"} : (memref<20480xf32>, memref<2048000xf32>, memref<1000xf32>, memref<10000xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<1505280xf32>, %weight: memref<9408xf32>, %output: memref<8028160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 147 : index
    %taps = arith.constant 49 : index
    %kernel_w = arith.constant 7 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 224 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %pad_h = arith.constant 3 : index
    %limit_h = arith.constant 226 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 221 : index
    %pad_w = arith.constant 3 : index
    %limit_w = arith.constant 226 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 221 : index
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
          %w = memref.load %weight[%weight_index] : memref<9408xf32>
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
        memref.store %sum, %output[%out_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %buf18: memref<1xi64>, %buf19: memref<1xi64>, %buf20: memref<1xi64>, %buf21: memref<1xi64>, %buf22: memref<1xi64>, %buf23: memref<1xi64>, %buf24: memref<1xi64>, %buf25: memref<1xi64>, %buf26: memref<1xi64>, %buf27: memref<1xi64>, %buf28: memref<1xi64>, %buf29: memref<1xi64>, %buf30: memref<1xi64>, %buf31: memref<1xi64>, %buf32: memref<1xi64>, %buf33: memref<1xi64>, %buf34: memref<1xi64>, %buf35: memref<1xi64>, %buf36: memref<1xi64>, %buf37: memref<1xi64>, %buf38: memref<1xi64>, %buf39: memref<1xi64>, %buf40: memref<1xi64>, %buf41: memref<1xi64>, %buf42: memref<1xi64>, %buf43: memref<1xi64>, %buf44: memref<1xi64>, %buf45: memref<1xi64>, %buf46: memref<1xi64>, %buf47: memref<1xi64>, %buf48: memref<1xi64>, %buf49: memref<1xi64>, %buf50: memref<1xi64>, %buf51: memref<1xi64>, %buf52: memref<1xi64>, %buf53: memref<1xi64>, %buf54: memref<1xi64>, %buf55: memref<1xi64>, %buf56: memref<1xi64>, %buf57: memref<1xi64>, %buf58: memref<1xi64>, %buf59: memref<1xi64>, %buf60: memref<1xi64>, %buf61: memref<1xi64>, %buf62: memref<1xi64>, %buf63: memref<1xi64>, %buf64: memref<1xi64>, %buf65: memref<1xi64>, %buf66: memref<1xi64>, %buf67: memref<1xi64>, %buf68: memref<1xi64>, %buf69: memref<1xi64>, %buf70: memref<1xi64>, %buf71: memref<1xi64>, %buf72: memref<1xi64>, %buf73: memref<1xi64>, %buf74: memref<1xi64>, %buf75: memref<1xi64>, %buf76: memref<1xi64>, %buf77: memref<1xi64>, %buf78: memref<1xi64>, %buf79: memref<1xi64>, %buf80: memref<1xi64>, %buf81: memref<1xi64>, %buf82: memref<1xi64>, %buf83: memref<1xi64>, %buf84: memref<1xi64>, %buf85: memref<1xi64>, %buf86: memref<1xi64>, %buf87: memref<1xi64>, %buf88: memref<1xi64>, %buf89: memref<1xi64>, %buf90: memref<1xi64>, %buf91: memref<1xi64>, %buf92: memref<1xi64>, %buf93: memref<1xi64>, %buf94: memref<1xi64>, %buf95: memref<1xi64>, %buf96: memref<1xi64>, %buf97: memref<1xi64>, %buf98: memref<1xi64>, %buf99: memref<1xi64>, %buf100: memref<1xi64>, %buf101: memref<1xi64>, %buf102: memref<1xi64>, %buf103: memref<1xi64>, %count: index) {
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
    %scalar52 = arith.constant 1 : i64
    %scalar53 = arith.constant 1 : i64
    %scalar54 = arith.constant 1 : i64
    %scalar55 = arith.constant 1 : i64
    %scalar56 = arith.constant 1 : i64
    %scalar57 = arith.constant 1 : i64
    %scalar58 = arith.constant 1 : i64
    %scalar59 = arith.constant 1 : i64
    %scalar60 = arith.constant 1 : i64
    %scalar61 = arith.constant 1 : i64
    %scalar62 = arith.constant 1 : i64
    %scalar63 = arith.constant 1 : i64
    %scalar64 = arith.constant 1 : i64
    %scalar65 = arith.constant 1 : i64
    %scalar66 = arith.constant 1 : i64
    %scalar67 = arith.constant 1 : i64
    %scalar68 = arith.constant 1 : i64
    %scalar69 = arith.constant 1 : i64
    %scalar70 = arith.constant 1 : i64
    %scalar71 = arith.constant 1 : i64
    %scalar72 = arith.constant 1 : i64
    %scalar73 = arith.constant 1 : i64
    %scalar74 = arith.constant 1 : i64
    %scalar75 = arith.constant 1 : i64
    %scalar76 = arith.constant 1 : i64
    %scalar77 = arith.constant 1 : i64
    %scalar78 = arith.constant 1 : i64
    %scalar79 = arith.constant 1 : i64
    %scalar80 = arith.constant 1 : i64
    %scalar81 = arith.constant 1 : i64
    %scalar82 = arith.constant 1 : i64
    %scalar83 = arith.constant 1 : i64
    %scalar84 = arith.constant 1 : i64
    %scalar85 = arith.constant 1 : i64
    %scalar86 = arith.constant 1 : i64
    %scalar87 = arith.constant 1 : i64
    %scalar88 = arith.constant 1 : i64
    %scalar89 = arith.constant 1 : i64
    %scalar90 = arith.constant 1 : i64
    %scalar91 = arith.constant 1 : i64
    %scalar92 = arith.constant 1 : i64
    %scalar93 = arith.constant 1 : i64
    %scalar94 = arith.constant 1 : i64
    %scalar95 = arith.constant 1 : i64
    %scalar96 = arith.constant 1 : i64
    %scalar97 = arith.constant 1 : i64
    %scalar98 = arith.constant 1 : i64
    %scalar99 = arith.constant 1 : i64
    %scalar100 = arith.constant 1 : i64
    %scalar101 = arith.constant 1 : i64
    %scalar102 = arith.constant 1 : i64
    %scalar103 = arith.constant 1 : i64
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
      %x52 = memref.load %buf52[%i] : memref<1xi64>
      %r52 = arith.addi %x52, %scalar52 : i64
      memref.store %r52, %buf52[%i] : memref<1xi64>
      %x53 = memref.load %buf53[%i] : memref<1xi64>
      %r53 = arith.addi %x53, %scalar53 : i64
      memref.store %r53, %buf53[%i] : memref<1xi64>
      %x54 = memref.load %buf54[%i] : memref<1xi64>
      %r54 = arith.addi %x54, %scalar54 : i64
      memref.store %r54, %buf54[%i] : memref<1xi64>
      %x55 = memref.load %buf55[%i] : memref<1xi64>
      %r55 = arith.addi %x55, %scalar55 : i64
      memref.store %r55, %buf55[%i] : memref<1xi64>
      %x56 = memref.load %buf56[%i] : memref<1xi64>
      %r56 = arith.addi %x56, %scalar56 : i64
      memref.store %r56, %buf56[%i] : memref<1xi64>
      %x57 = memref.load %buf57[%i] : memref<1xi64>
      %r57 = arith.addi %x57, %scalar57 : i64
      memref.store %r57, %buf57[%i] : memref<1xi64>
      %x58 = memref.load %buf58[%i] : memref<1xi64>
      %r58 = arith.addi %x58, %scalar58 : i64
      memref.store %r58, %buf58[%i] : memref<1xi64>
      %x59 = memref.load %buf59[%i] : memref<1xi64>
      %r59 = arith.addi %x59, %scalar59 : i64
      memref.store %r59, %buf59[%i] : memref<1xi64>
      %x60 = memref.load %buf60[%i] : memref<1xi64>
      %r60 = arith.addi %x60, %scalar60 : i64
      memref.store %r60, %buf60[%i] : memref<1xi64>
      %x61 = memref.load %buf61[%i] : memref<1xi64>
      %r61 = arith.addi %x61, %scalar61 : i64
      memref.store %r61, %buf61[%i] : memref<1xi64>
      %x62 = memref.load %buf62[%i] : memref<1xi64>
      %r62 = arith.addi %x62, %scalar62 : i64
      memref.store %r62, %buf62[%i] : memref<1xi64>
      %x63 = memref.load %buf63[%i] : memref<1xi64>
      %r63 = arith.addi %x63, %scalar63 : i64
      memref.store %r63, %buf63[%i] : memref<1xi64>
      %x64 = memref.load %buf64[%i] : memref<1xi64>
      %r64 = arith.addi %x64, %scalar64 : i64
      memref.store %r64, %buf64[%i] : memref<1xi64>
      %x65 = memref.load %buf65[%i] : memref<1xi64>
      %r65 = arith.addi %x65, %scalar65 : i64
      memref.store %r65, %buf65[%i] : memref<1xi64>
      %x66 = memref.load %buf66[%i] : memref<1xi64>
      %r66 = arith.addi %x66, %scalar66 : i64
      memref.store %r66, %buf66[%i] : memref<1xi64>
      %x67 = memref.load %buf67[%i] : memref<1xi64>
      %r67 = arith.addi %x67, %scalar67 : i64
      memref.store %r67, %buf67[%i] : memref<1xi64>
      %x68 = memref.load %buf68[%i] : memref<1xi64>
      %r68 = arith.addi %x68, %scalar68 : i64
      memref.store %r68, %buf68[%i] : memref<1xi64>
      %x69 = memref.load %buf69[%i] : memref<1xi64>
      %r69 = arith.addi %x69, %scalar69 : i64
      memref.store %r69, %buf69[%i] : memref<1xi64>
      %x70 = memref.load %buf70[%i] : memref<1xi64>
      %r70 = arith.addi %x70, %scalar70 : i64
      memref.store %r70, %buf70[%i] : memref<1xi64>
      %x71 = memref.load %buf71[%i] : memref<1xi64>
      %r71 = arith.addi %x71, %scalar71 : i64
      memref.store %r71, %buf71[%i] : memref<1xi64>
      %x72 = memref.load %buf72[%i] : memref<1xi64>
      %r72 = arith.addi %x72, %scalar72 : i64
      memref.store %r72, %buf72[%i] : memref<1xi64>
      %x73 = memref.load %buf73[%i] : memref<1xi64>
      %r73 = arith.addi %x73, %scalar73 : i64
      memref.store %r73, %buf73[%i] : memref<1xi64>
      %x74 = memref.load %buf74[%i] : memref<1xi64>
      %r74 = arith.addi %x74, %scalar74 : i64
      memref.store %r74, %buf74[%i] : memref<1xi64>
      %x75 = memref.load %buf75[%i] : memref<1xi64>
      %r75 = arith.addi %x75, %scalar75 : i64
      memref.store %r75, %buf75[%i] : memref<1xi64>
      %x76 = memref.load %buf76[%i] : memref<1xi64>
      %r76 = arith.addi %x76, %scalar76 : i64
      memref.store %r76, %buf76[%i] : memref<1xi64>
      %x77 = memref.load %buf77[%i] : memref<1xi64>
      %r77 = arith.addi %x77, %scalar77 : i64
      memref.store %r77, %buf77[%i] : memref<1xi64>
      %x78 = memref.load %buf78[%i] : memref<1xi64>
      %r78 = arith.addi %x78, %scalar78 : i64
      memref.store %r78, %buf78[%i] : memref<1xi64>
      %x79 = memref.load %buf79[%i] : memref<1xi64>
      %r79 = arith.addi %x79, %scalar79 : i64
      memref.store %r79, %buf79[%i] : memref<1xi64>
      %x80 = memref.load %buf80[%i] : memref<1xi64>
      %r80 = arith.addi %x80, %scalar80 : i64
      memref.store %r80, %buf80[%i] : memref<1xi64>
      %x81 = memref.load %buf81[%i] : memref<1xi64>
      %r81 = arith.addi %x81, %scalar81 : i64
      memref.store %r81, %buf81[%i] : memref<1xi64>
      %x82 = memref.load %buf82[%i] : memref<1xi64>
      %r82 = arith.addi %x82, %scalar82 : i64
      memref.store %r82, %buf82[%i] : memref<1xi64>
      %x83 = memref.load %buf83[%i] : memref<1xi64>
      %r83 = arith.addi %x83, %scalar83 : i64
      memref.store %r83, %buf83[%i] : memref<1xi64>
      %x84 = memref.load %buf84[%i] : memref<1xi64>
      %r84 = arith.addi %x84, %scalar84 : i64
      memref.store %r84, %buf84[%i] : memref<1xi64>
      %x85 = memref.load %buf85[%i] : memref<1xi64>
      %r85 = arith.addi %x85, %scalar85 : i64
      memref.store %r85, %buf85[%i] : memref<1xi64>
      %x86 = memref.load %buf86[%i] : memref<1xi64>
      %r86 = arith.addi %x86, %scalar86 : i64
      memref.store %r86, %buf86[%i] : memref<1xi64>
      %x87 = memref.load %buf87[%i] : memref<1xi64>
      %r87 = arith.addi %x87, %scalar87 : i64
      memref.store %r87, %buf87[%i] : memref<1xi64>
      %x88 = memref.load %buf88[%i] : memref<1xi64>
      %r88 = arith.addi %x88, %scalar88 : i64
      memref.store %r88, %buf88[%i] : memref<1xi64>
      %x89 = memref.load %buf89[%i] : memref<1xi64>
      %r89 = arith.addi %x89, %scalar89 : i64
      memref.store %r89, %buf89[%i] : memref<1xi64>
      %x90 = memref.load %buf90[%i] : memref<1xi64>
      %r90 = arith.addi %x90, %scalar90 : i64
      memref.store %r90, %buf90[%i] : memref<1xi64>
      %x91 = memref.load %buf91[%i] : memref<1xi64>
      %r91 = arith.addi %x91, %scalar91 : i64
      memref.store %r91, %buf91[%i] : memref<1xi64>
      %x92 = memref.load %buf92[%i] : memref<1xi64>
      %r92 = arith.addi %x92, %scalar92 : i64
      memref.store %r92, %buf92[%i] : memref<1xi64>
      %x93 = memref.load %buf93[%i] : memref<1xi64>
      %r93 = arith.addi %x93, %scalar93 : i64
      memref.store %r93, %buf93[%i] : memref<1xi64>
      %x94 = memref.load %buf94[%i] : memref<1xi64>
      %r94 = arith.addi %x94, %scalar94 : i64
      memref.store %r94, %buf94[%i] : memref<1xi64>
      %x95 = memref.load %buf95[%i] : memref<1xi64>
      %r95 = arith.addi %x95, %scalar95 : i64
      memref.store %r95, %buf95[%i] : memref<1xi64>
      %x96 = memref.load %buf96[%i] : memref<1xi64>
      %r96 = arith.addi %x96, %scalar96 : i64
      memref.store %r96, %buf96[%i] : memref<1xi64>
      %x97 = memref.load %buf97[%i] : memref<1xi64>
      %r97 = arith.addi %x97, %scalar97 : i64
      memref.store %r97, %buf97[%i] : memref<1xi64>
      %x98 = memref.load %buf98[%i] : memref<1xi64>
      %r98 = arith.addi %x98, %scalar98 : i64
      memref.store %r98, %buf98[%i] : memref<1xi64>
      %x99 = memref.load %buf99[%i] : memref<1xi64>
      %r99 = arith.addi %x99, %scalar99 : i64
      memref.store %r99, %buf99[%i] : memref<1xi64>
      %x100 = memref.load %buf100[%i] : memref<1xi64>
      %r100 = arith.addi %x100, %scalar100 : i64
      memref.store %r100, %buf100[%i] : memref<1xi64>
      %x101 = memref.load %buf101[%i] : memref<1xi64>
      %r101 = arith.addi %x101, %scalar101 : i64
      memref.store %r101, %buf101[%i] : memref<1xi64>
      %x102 = memref.load %buf102[%i] : memref<1xi64>
      %r102 = arith.addi %x102, %scalar102 : i64
      memref.store %r102, %buf102[%i] : memref<1xi64>
      %x103 = memref.load %buf103[%i] : memref<1xi64>
      %r103 = arith.addi %x103, %scalar103 : i64
      memref.store %r103, %buf103[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<8028160xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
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

  func.func @bn_reduce_shifted(%x: memref<8028160xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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

  func.func @bn_update(%running_mean: memref<64xf32>, %running_var: memref<64xf32>, %save_mean: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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

  func.func @bn_apply(%x: memref<8028160xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<8028160xf32>, %count: index) {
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

  func.func @to_nhwc(%input: memref<2007040xf32>, %nhwc: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 3136 : index
    %bstride = arith.constant 200704 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 64 : index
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
          %x = memref.load %input[%addr] : memref<2007040xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_gemm(%a: memref<2007040xf32>, %b: memref<4096xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<2007040xf32>
          %bv = memref.load %b[%b_index] : memref<4096xf32>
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

  func.func @bn_partials_shifted_0(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 200704 : index
    %channels = arith.constant 64 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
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
        memref.store %t, %partial[%out_index] : memref<14336xf32>
        memref.store %t2, %partial2[%out_index] : memref<14336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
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
        %shift = memref.load %x[%channel] : memref<2007040xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_0(%x: memref<2007040xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_to_nchw(%src: memref<2007040xf32>, %dst: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<2007040xf32>
      memref.store %v, %dst[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<2007040xf32>, %weight: memref<36864xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 56 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 56 : index
    %extent_h = arith.constant 56 : index
    %shift_h = arith.constant 55 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 56 : index
    %extent_w = arith.constant 56 : index
    %shift_w = arith.constant 55 : index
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
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %padded_w = arith.addi %ow, %kw : index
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
          %w = memref.load %weight[%weight_index] : memref<36864xf32>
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
        memref.store %sum, %output[%out_index] : memref<2007040xf32>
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

  func.func @bn_reduce_shifted_1(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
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

  func.func @conv_nhwc_gemm_0(%a: memref<2007040xf32>, %b: memref<16384xf32>, %c: memref<8028160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<2007040xf32>
          %bv = memref.load %b[%b_index] : memref<16384xf32>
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

  func.func @bn_stats(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 802816 : index
    %channels = arith.constant 256 : index
    %d = arith.constant 31360 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46F50000 : f32
    %fdegrees = arith.constant 0x46F4FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<8028160xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<8028160xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_2(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<8028160xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_3(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<8028160xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<8028160xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_1(%a: memref<8028160xf32>, %b: memref<16384xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<8028160xf32>
          %bv = memref.load %b[%b_index] : memref<16384xf32>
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

  func.func @bn_apply_4(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %operand0: memref<8028160xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<8028160xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<8028160xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_2(%a: memref<8028160xf32>, %b: memref<32768xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<8028160xf32>
          %bv = memref.load %b[%b_index] : memref<32768xf32>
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
    %channels = arith.constant 128 : index
    %chunk = arith.constant 140 : index
    %chunks = arith.constant 224 : index
    %per_plane = arith.constant 22 : index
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
        memref.store %t, %partial[%out_index] : memref<28672xf32>
        memref.store %t2, %partial2[%out_index] : memref<28672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<4014080xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 224 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 128 : index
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
        %shift = memref.load %x[%channel] : memref<4014080xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_5(%x: memref<4014080xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_im2col(%x: memref<4014080xf32>, %col: memref<9142272xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %c3 = arith.constant 3 : index
    %c28 = arith.constant 28 : index
    %c10 = arith.constant 10 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c32 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c32 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c28 : index
      %r3 = arith.divui %r2, %c28 : index
      %oy = arith.remui %r3, %c28 : index
      %nb_raw = arith.divui %r3, %c28 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c2 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c57 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c55 : index
      %iy = arith.remui %sy, %c56 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c57 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c55 : index
      %ix = arith.remui %sx, %c56 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c56 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c56 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c128 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<4014080xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<9142272xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc(%w: memref<147456xf32>, %out: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %c9 = arith.constant 9 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c32 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c32 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c128 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<147456xf32>
      memref.store %wl, %out[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<9142272xf32>, %b: memref<147456xf32>, %c: memref<2031616xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 1152 : index
    %rb = arith.constant 7936 : index
    %sb = arith.constant 576 : index
    %sa = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<9142272xf32>
          %bv = memref.load %b[%b_index] : memref<147456xf32>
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
        memref.store %dot, %c[%c_index] : memref<2031616xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<2031616xf32>, %out: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1015808 = arith.constant 1015808 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<2031616xf32>
      %q1 = arith.addi %i, %c1015808 : index
      %v1 = memref.load %w[%q1] : memref<2031616xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 100352 : index
    %channels = arith.constant 128 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<1003520xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<1003520xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<20480xf32>
        memref.store %t2, %partial2[%out_index] : memref<20480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 160 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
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
        %shift = memref.load %x[%channel] : memref<1003520xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply_6(%x: memref<1003520xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_3(%a: memref<1003520xf32>, %b: memref<65536xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<1003520xf32>
          %bv = memref.load %b[%b_index] : memref<65536xf32>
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
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_0(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 401408 : index
    %channels = arith.constant 512 : index
    %d = arith.constant 7840 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45F50000 : f32
    %fdegrees = arith.constant 0x45F4F800 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<4014080xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<4014080xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_7(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<4014080xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_0(%x: memref<8028160xf32>, %col: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c28 = arith.constant 28 : index
    %c10 = arith.constant 10 : index
    %c2 = arith.constant 2 : index
    %c56 = arith.constant 56 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c64 : index
      %ox = arith.remui %r0, %c28 : index
      %r1 = arith.divui %r0, %c28 : index
      %oy = arith.remui %r1, %c28 : index
      %nb_raw = arith.divui %r1, %c28 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %py = arith.muli %oy, %c2 : index
      %px = arith.muli %ox, %c2 : index
      %iny = arith.cmpi ult, %py, %c56 : index
      %iy = arith.remui %py, %c56 : index
      %inx = arith.cmpi ult, %px, %c56 : index
      %ix = arith.remui %px, %c56 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c56 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c56 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c256 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<8028160xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_4(%a: memref<2007040xf32>, %b: memref<131072xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 256 : index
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
          %bv = memref.load %b[%b_index] : memref<131072xf32>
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
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_8(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<4014080xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<4014080xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_5(%a: memref<4014080xf32>, %b: memref<65536xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 512 : index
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
          %bv = memref.load %b[%b_index] : memref<65536xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_to_nchw_0(%src: memref<1003520xf32>, %dst: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 784 : index
    %channels = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<1003520xf32>
      memref.store %v, %dst[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<1003520xf32>, %weight: memref<147456xf32>, %output: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 784 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 28 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 28 : index
    %extent_h = arith.constant 28 : index
    %shift_h = arith.constant 27 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 28 : index
    %extent_w = arith.constant 28 : index
    %shift_w = arith.constant 27 : index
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
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %padded_w = arith.addi %ow, %kw : index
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %count: index) {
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

  func.func @bn_apply_9(%x: memref<1003520xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<1003520xf32>, %count: index) {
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

  func.func @to_nhwc_0(%input: memref<1003520xf32>, %nhwc: memref<1003520xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 784 : index
    %bstride = arith.constant 100352 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 128 : index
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
          %x = memref.load %input[%addr] : memref<1003520xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_10(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %operand0: memref<4014080xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<4014080xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<4014080xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_6(%a: memref<4014080xf32>, %b: memref<131072xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 512 : index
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
          %bv = memref.load %b[%b_index] : memref<131072xf32>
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

  func.func @bn_stats_1(%x: memref<2007040xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 200704 : index
    %channels = arith.constant 256 : index
    %d = arith.constant 7840 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45F50000 : f32
    %fdegrees = arith.constant 0x45F4F800 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<2007040xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<2007040xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_11(%x: memref<2007040xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_im2col_1(%x: memref<2007040xf32>, %col: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c10 = arith.constant 10 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c64 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c14 : index
      %r3 = arith.divui %r2, %c14 : index
      %oy = arith.remui %r3, %c14 : index
      %nb_raw = arith.divui %r3, %c14 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c2 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c29 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c27 : index
      %iy = arith.remui %sy, %c28 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c29 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c27 : index
      %ix = arith.remui %sx, %c28 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c28 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c28 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c256 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<2007040xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_0(%w: memref<589824xf32>, %out: memref<589824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c9 = arith.constant 9 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c64 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c256 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<589824xf32>
      memref.store %wl, %out[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<4718592xf32>, %b: memref<589824xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 2304 : index
    %rb = arith.constant 2048 : index
    %sb = arith.constant 576 : index
    %sa = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<4718592xf32>
          %bv = memref.load %b[%b_index] : memref<589824xf32>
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
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<2097152xf32>, %out: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c524288 = arith.constant 524288 : index
    %c1048576 = arith.constant 1048576 : index
    %c1572864 = arith.constant 1572864 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<2097152xf32>
      %q1 = arith.addi %i, %c524288 : index
      %v1 = memref.load %w[%q1] : memref<2097152xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c1048576 : index
      %v2 = memref.load %w[%q2] : memref<2097152xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c1572864 : index
      %v3 = memref.load %w[%q3] : memref<2097152xf32>
      %s3 = arith.addf %s2, %v3 : f32
      memref.store %s3, %out[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_2(%x: memref<501760xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 50176 : index
    %channels = arith.constant 256 : index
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
          %s_v = memref.load %x[%s_a] : memref<501760xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_12(%x: memref<501760xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_7(%a: memref<501760xf32>, %b: memref<262144xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<501760xf32>
          %bv = memref.load %b[%b_index] : memref<262144xf32>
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

  func.func @bn_stats_3(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %variance: memref<1024xf32>, %running_mean: memref<1024xf32>, %running_var: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 200704 : index
    %channels = arith.constant 1024 : index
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
          %s_v = memref.load %x[%s_a] : memref<2007040xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<2007040xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_13(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<2007040xf32>
      %mean = memref.load %save_mean[%channel] : memref<1024xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1024xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1024xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1024xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_2(%x: memref<4014080xf32>, %col: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c14 = arith.constant 14 : index
    %c10 = arith.constant 10 : index
    %c2 = arith.constant 2 : index
    %c28 = arith.constant 28 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c128 : index
      %ox = arith.remui %r0, %c14 : index
      %r1 = arith.divui %r0, %c14 : index
      %oy = arith.remui %r1, %c14 : index
      %nb_raw = arith.divui %r1, %c14 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %py = arith.muli %oy, %c2 : index
      %px = arith.muli %ox, %c2 : index
      %iny = arith.cmpi ult, %py, %c28 : index
      %iy = arith.remui %py, %c28 : index
      %inx = arith.cmpi ult, %px, %c28 : index
      %ix = arith.remui %px, %c28 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c28 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c28 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c512 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<4014080xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_8(%a: memref<1003520xf32>, %b: memref<524288xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<1003520xf32>
          %bv = memref.load %b[%b_index] : memref<524288xf32>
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

  func.func @bn_apply_14(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 1024 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<2007040xf32>
      %mean = memref.load %save_mean[%channel] : memref<1024xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1024xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1024xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1024xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<2007040xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<2007040xf32>, %b: memref<262144xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 1024 : index
    %rb = arith.constant 1960 : index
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
          %av = memref.load %a[%a_index] : memref<2007040xf32>
          %bv = memref.load %b[%b_index] : memref<262144xf32>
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

  func.func @conv_nhwc_reduce_1(%w: memref<1003520xf32>, %out: memref<501760xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c501760 = arith.constant 501760 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1003520xf32>
      %q1 = arith.addi %i, %c501760 : index
      %v1 = memref.load %w[%q1] : memref<1003520xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<501760xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_3(%x: memref<501760xf32>, %col: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c10 = arith.constant 10 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c64 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c14 : index
      %r3 = arith.divui %r2, %c14 : index
      %oy = arith.remui %r3, %c14 : index
      %nb_raw = arith.divui %r3, %c14 : index
      %nb = arith.remui %nb_raw, %c10 : index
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
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c256 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<501760xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_15(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %operand0: memref<2007040xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 1024 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<2007040xf32>
      %mean = memref.load %save_mean[%channel] : memref<1024xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1024xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1024xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1024xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<2007040xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<2007040xf32>, %b: memref<524288xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 1024 : index
    %rb = arith.constant 1960 : index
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
          %av = memref.load %a[%a_index] : memref<2007040xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<2007040xf32>, %out: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1003520 = arith.constant 1003520 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<2007040xf32>
      %q1 = arith.addi %i, %c1003520 : index
      %v1 = memref.load %w[%q1] : memref<2007040xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_4(%x: memref<1003520xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 100352 : index
    %channels = arith.constant 512 : index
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
          %s_v = memref.load %x[%s_a] : memref<1003520xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<1003520xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_16(%x: memref<1003520xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 512 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_im2col_4(%x: memref<1003520xf32>, %col: memref<2359296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c3 = arith.constant 3 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c128 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c7 : index
      %r3 = arith.divui %r2, %c7 : index
      %oy = arith.remui %r3, %c7 : index
      %nb_raw = arith.divui %r3, %c7 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c2 : index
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
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c512 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<1003520xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_1(%w: memref<2359296xf32>, %out: memref<2359296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<2359296xf32>
      memref.store %wl, %out[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<2359296xf32>, %b: memref<2359296xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4608 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 4608 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 576 : index
    %sa = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<2359296xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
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
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_3(%w: memref<2097152xf32>, %out: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c262144 = arith.constant 262144 : index
    %c524288 = arith.constant 524288 : index
    %c786432 = arith.constant 786432 : index
    %c1048576 = arith.constant 1048576 : index
    %c1310720 = arith.constant 1310720 : index
    %c1572864 = arith.constant 1572864 : index
    %c1835008 = arith.constant 1835008 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<2097152xf32>
      %q1 = arith.addi %i, %c262144 : index
      %v1 = memref.load %w[%q1] : memref<2097152xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c524288 : index
      %v2 = memref.load %w[%q2] : memref<2097152xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c786432 : index
      %v3 = memref.load %w[%q3] : memref<2097152xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c1048576 : index
      %v4 = memref.load %w[%q4] : memref<2097152xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c1310720 : index
      %v5 = memref.load %w[%q5] : memref<2097152xf32>
      %s5 = arith.addf %s4, %v5 : f32
      %q6 = arith.addi %i, %c1572864 : index
      %v6 = memref.load %w[%q6] : memref<2097152xf32>
      %s6 = arith.addf %s5, %v6 : f32
      %q7 = arith.addi %i, %c1835008 : index
      %v7 = memref.load %w[%q7] : memref<2097152xf32>
      %s7 = arith.addf %s6, %v7 : f32
      memref.store %s7, %out[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_5(%x: memref<250880xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 25088 : index
    %channels = arith.constant 512 : index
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
          %s_v = memref.load %x[%s_a] : memref<250880xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_17(%x: memref<250880xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @conv_nhwc_gemm_9(%a: memref<250880xf32>, %b: memref<1048576xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 2048 : index
    %pb = arith.constant 512 : index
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
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_6(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %variance: memref<2048xf32>, %running_mean: memref<2048xf32>, %running_var: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 100352 : index
    %channels = arith.constant 2048 : index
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
          %s_v = memref.load %x[%s_a] : memref<1003520xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<1003520xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<2048xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<2048xf32>
        memref.store %var, %variance[%slot_index] : memref<2048xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<2048xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<2048xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<2048xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<2048xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_18(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %weight: memref<2048xf32>, %bias: memref<2048xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1003520xf32>
      %mean = memref.load %save_mean[%channel] : memref<2048xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<2048xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<2048xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<2048xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_5(%x: memref<2007040xf32>, %col: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c256 = arith.constant 256 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c2 = arith.constant 2 : index
    %c14 = arith.constant 14 : index
    %c1024 = arith.constant 1024 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c256 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c256 : index
      %ox = arith.remui %r0, %c7 : index
      %r1 = arith.divui %r0, %c7 : index
      %oy = arith.remui %r1, %c7 : index
      %nb_raw = arith.divui %r1, %c7 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %py = arith.muli %oy, %c2 : index
      %px = arith.muli %ox, %c2 : index
      %iny = arith.cmpi ult, %py, %c14 : index
      %iy = arith.remui %py, %c14 : index
      %inx = arith.cmpi ult, %px, %c14 : index
      %ix = arith.remui %px, %c14 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c14 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c14 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c1024 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<2007040xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_4(%a: memref<524288xf32>, %b: memref<2097152xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 2048 : index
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
          %bv = memref.load %b[%b_index] : memref<2097152xf32>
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
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_4(%w: memref<2097152xf32>, %out: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1048576 = arith.constant 1048576 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<2097152xf32>
      %q1 = arith.addi %i, %c1048576 : index
      %v1 = memref.load %w[%q1] : memref<2097152xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_19(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %weight: memref<2048xf32>, %bias: memref<2048xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1003520xf32>
      %mean = memref.load %save_mean[%channel] : memref<2048xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<2048xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<2048xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<2048xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<1003520xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<1003520xf32>, %b: memref<1048576xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 2048 : index
    %rb = arith.constant 490 : index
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
          %av = memref.load %a[%a_index] : memref<1003520xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_5(%w: memref<1003520xf32>, %out: memref<250880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c250880 = arith.constant 250880 : index
    %c501760 = arith.constant 501760 : index
    %c752640 = arith.constant 752640 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1003520xf32>
      %q1 = arith.addi %i, %c250880 : index
      %v1 = memref.load %w[%q1] : memref<1003520xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c501760 : index
      %v2 = memref.load %w[%q2] : memref<1003520xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c752640 : index
      %v3 = memref.load %w[%q3] : memref<1003520xf32>
      %s3 = arith.addf %s2, %v3 : f32
      memref.store %s3, %out[%i] : memref<250880xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col_6(%x: memref<250880xf32>, %col: memref<2359296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c3 = arith.constant 3 : index
    %c7 = arith.constant 7 : index
    %c10 = arith.constant 10 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c128 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c7 : index
      %r3 = arith.divui %r2, %c7 : index
      %oy = arith.remui %r3, %c7 : index
      %nb_raw = arith.divui %r3, %c7 : index
      %nb = arith.remui %nb_raw, %c10 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c8 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c6 : index
      %iy = arith.remui %sy, %c7 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c8 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c6 : index
      %ix = arith.remui %sx, %c7 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c7 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c7 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c512 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<250880xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_20(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %weight: memref<2048xf32>, %bias: memref<2048xf32>, %operand0: memref<1003520xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<1003520xf32>
      %mean = memref.load %save_mean[%channel] : memref<2048xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<2048xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<2048xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<2048xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<1003520xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw_1(%src: memref<1003520xf32>, %dst: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<1003520xf32>
      memref.store %v, %dst[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<1003520xf32>, %output: memref<20480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 7 : index
    %width = arith.constant 7 : index
    %plane = arith.constant 49 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 2048 : index
    %outer_pitch = arith.constant 100352 : index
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
          %loaded = memref.load %input[%address] : memref<1003520xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<20480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gemm_warp(%x: memref<20480xf32>, %w: memref<2048000xf32>, %bias: memref<1000xf32>, %out: memref<10000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1000 : index
    %steps = arith.constant 16 : index
    %step_pitch = arith.constant 128 : index
    %x_pitch = arith.constant 2048 : index
    %w_pitch = arith.constant 2048 : index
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
          %xv0 = memref.load %x[%xi0] : memref<20480xf32>
          %wv0 = memref.load %w[%wi0] : memref<2048000xf32>
          %sum0 = math.fma %xv0, %wv0, %acc0 : f32
          %xi1 = arith.addi %x_step, %column1 : index
          %wi1 = arith.addi %w_step, %column1 : index
          %xv1 = memref.load %x[%xi1] : memref<20480xf32>
          %wv1 = memref.load %w[%wi1] : memref<2048000xf32>
          %sum1 = math.fma %xv1, %wv1, %sum0 : f32
          %xi2 = arith.addi %x_step, %column2 : index
          %wi2 = arith.addi %w_step, %column2 : index
          %xv2 = memref.load %x[%xi2] : memref<20480xf32>
          %wv2 = memref.load %w[%wi2] : memref<2048000xf32>
          %sum2 = math.fma %xv2, %wv2, %sum1 : f32
          %xi3 = arith.addi %x_step, %column3 : index
          %wi3 = arith.addi %w_step, %column3 : index
          %xv3 = memref.load %x[%xi3] : memref<20480xf32>
          %wv3 = memref.load %w[%wi3] : memref<2048000xf32>
          %sum3 = math.fma %xv3, %wv3, %sum2 : f32
          %first0 = arith.cmpi eq, %column0, %zero : index
          %bsel0 = arith.select %first0, %bv, %initial : f32
          %xi4 = arith.addi %x_step, %column4 : index
          %wi4 = arith.addi %w_step, %column4 : index
          %xv4 = memref.load %x[%xi4] : memref<20480xf32>
          %wv4 = memref.load %w[%wi4] : memref<2048000xf32>
          %sum4 = math.fma %xv4, %wv4, %acc1 : f32
          %xi5 = arith.addi %x_step, %column5 : index
          %wi5 = arith.addi %w_step, %column5 : index
          %xv5 = memref.load %x[%xi5] : memref<20480xf32>
          %wv5 = memref.load %w[%wi5] : memref<2048000xf32>
          %sum5 = math.fma %xv5, %wv5, %sum4 : f32
          %xi6 = arith.addi %x_step, %column6 : index
          %wi6 = arith.addi %w_step, %column6 : index
          %xv6 = memref.load %x[%xi6] : memref<20480xf32>
          %wv6 = memref.load %w[%wi6] : memref<2048000xf32>
          %sum6 = math.fma %xv6, %wv6, %sum5 : f32
          %xi7 = arith.addi %x_step, %column7 : index
          %wi7 = arith.addi %w_step, %column7 : index
          %xv7 = memref.load %x[%xi7] : memref<20480xf32>
          %wv7 = memref.load %w[%wi7] : memref<2048000xf32>
          %sum7 = math.fma %xv7, %wv7, %sum6 : f32
          %first1 = arith.cmpi eq, %column4, %zero : index
          %bsel1 = arith.select %first1, %bv, %initial : f32
          %xi8 = arith.addi %x_step, %column8 : index
          %wi8 = arith.addi %w_step, %column8 : index
          %xv8 = memref.load %x[%xi8] : memref<20480xf32>
          %wv8 = memref.load %w[%wi8] : memref<2048000xf32>
          %sum8 = math.fma %xv8, %wv8, %acc2 : f32
          %xi9 = arith.addi %x_step, %column9 : index
          %wi9 = arith.addi %w_step, %column9 : index
          %xv9 = memref.load %x[%xi9] : memref<20480xf32>
          %wv9 = memref.load %w[%wi9] : memref<2048000xf32>
          %sum9 = math.fma %xv9, %wv9, %sum8 : f32
          %xi10 = arith.addi %x_step, %column10 : index
          %wi10 = arith.addi %w_step, %column10 : index
          %xv10 = memref.load %x[%xi10] : memref<20480xf32>
          %wv10 = memref.load %w[%wi10] : memref<2048000xf32>
          %sum10 = math.fma %xv10, %wv10, %sum9 : f32
          %xi11 = arith.addi %x_step, %column11 : index
          %wi11 = arith.addi %w_step, %column11 : index
          %xv11 = memref.load %x[%xi11] : memref<20480xf32>
          %wv11 = memref.load %w[%wi11] : memref<2048000xf32>
          %sum11 = math.fma %xv11, %wv11, %sum10 : f32
          %first2 = arith.cmpi eq, %column8, %zero : index
          %bsel2 = arith.select %first2, %bv, %initial : f32
          %xi12 = arith.addi %x_step, %column12 : index
          %wi12 = arith.addi %w_step, %column12 : index
          %xv12 = memref.load %x[%xi12] : memref<20480xf32>
          %wv12 = memref.load %w[%wi12] : memref<2048000xf32>
          %sum12 = math.fma %xv12, %wv12, %acc3 : f32
          %xi13 = arith.addi %x_step, %column13 : index
          %wi13 = arith.addi %w_step, %column13 : index
          %xv13 = memref.load %x[%xi13] : memref<20480xf32>
          %wv13 = memref.load %w[%wi13] : memref<2048000xf32>
          %sum13 = math.fma %xv13, %wv13, %sum12 : f32
          %xi14 = arith.addi %x_step, %column14 : index
          %wi14 = arith.addi %w_step, %column14 : index
          %xv14 = memref.load %x[%xi14] : memref<20480xf32>
          %wv14 = memref.load %w[%wi14] : memref<2048000xf32>
          %sum14 = math.fma %xv14, %wv14, %sum13 : f32
          %xi15 = arith.addi %x_step, %column15 : index
          %wi15 = arith.addi %w_step, %column15 : index
          %xv15 = memref.load %x[%xi15] : memref<20480xf32>
          %wv15 = memref.load %w[%wi15] : memref<2048000xf32>
          %sum15 = math.fma %xv15, %wv15, %sum14 : f32
          %first3 = arith.cmpi eq, %column12, %zero : index
          %bsel3 = arith.select %first3, %bv, %initial : f32
          %xi16 = arith.addi %x_step, %column16 : index
          %wi16 = arith.addi %w_step, %column16 : index
          %xv16 = memref.load %x[%xi16] : memref<20480xf32>
          %wv16 = memref.load %w[%wi16] : memref<2048000xf32>
          %sum16 = math.fma %xv16, %wv16, %acc4 : f32
          %xi17 = arith.addi %x_step, %column17 : index
          %wi17 = arith.addi %w_step, %column17 : index
          %xv17 = memref.load %x[%xi17] : memref<20480xf32>
          %wv17 = memref.load %w[%wi17] : memref<2048000xf32>
          %sum17 = math.fma %xv17, %wv17, %sum16 : f32
          %xi18 = arith.addi %x_step, %column18 : index
          %wi18 = arith.addi %w_step, %column18 : index
          %xv18 = memref.load %x[%xi18] : memref<20480xf32>
          %wv18 = memref.load %w[%wi18] : memref<2048000xf32>
          %sum18 = math.fma %xv18, %wv18, %sum17 : f32
          %xi19 = arith.addi %x_step, %column19 : index
          %wi19 = arith.addi %w_step, %column19 : index
          %xv19 = memref.load %x[%xi19] : memref<20480xf32>
          %wv19 = memref.load %w[%wi19] : memref<2048000xf32>
          %sum19 = math.fma %xv19, %wv19, %sum18 : f32
          %first4 = arith.cmpi eq, %column16, %zero : index
          %bsel4 = arith.select %first4, %bv, %initial : f32
          %xi20 = arith.addi %x_step, %column20 : index
          %wi20 = arith.addi %w_step, %column20 : index
          %xv20 = memref.load %x[%xi20] : memref<20480xf32>
          %wv20 = memref.load %w[%wi20] : memref<2048000xf32>
          %sum20 = math.fma %xv20, %wv20, %acc5 : f32
          %xi21 = arith.addi %x_step, %column21 : index
          %wi21 = arith.addi %w_step, %column21 : index
          %xv21 = memref.load %x[%xi21] : memref<20480xf32>
          %wv21 = memref.load %w[%wi21] : memref<2048000xf32>
          %sum21 = math.fma %xv21, %wv21, %sum20 : f32
          %xi22 = arith.addi %x_step, %column22 : index
          %wi22 = arith.addi %w_step, %column22 : index
          %xv22 = memref.load %x[%xi22] : memref<20480xf32>
          %wv22 = memref.load %w[%wi22] : memref<2048000xf32>
          %sum22 = math.fma %xv22, %wv22, %sum21 : f32
          %xi23 = arith.addi %x_step, %column23 : index
          %wi23 = arith.addi %w_step, %column23 : index
          %xv23 = memref.load %x[%xi23] : memref<20480xf32>
          %wv23 = memref.load %w[%wi23] : memref<2048000xf32>
          %sum23 = math.fma %xv23, %wv23, %sum22 : f32
          %first5 = arith.cmpi eq, %column20, %zero : index
          %bsel5 = arith.select %first5, %bv, %initial : f32
          %xi24 = arith.addi %x_step, %column24 : index
          %wi24 = arith.addi %w_step, %column24 : index
          %xv24 = memref.load %x[%xi24] : memref<20480xf32>
          %wv24 = memref.load %w[%wi24] : memref<2048000xf32>
          %sum24 = math.fma %xv24, %wv24, %acc6 : f32
          %xi25 = arith.addi %x_step, %column25 : index
          %wi25 = arith.addi %w_step, %column25 : index
          %xv25 = memref.load %x[%xi25] : memref<20480xf32>
          %wv25 = memref.load %w[%wi25] : memref<2048000xf32>
          %sum25 = math.fma %xv25, %wv25, %sum24 : f32
          %xi26 = arith.addi %x_step, %column26 : index
          %wi26 = arith.addi %w_step, %column26 : index
          %xv26 = memref.load %x[%xi26] : memref<20480xf32>
          %wv26 = memref.load %w[%wi26] : memref<2048000xf32>
          %sum26 = math.fma %xv26, %wv26, %sum25 : f32
          %xi27 = arith.addi %x_step, %column27 : index
          %wi27 = arith.addi %w_step, %column27 : index
          %xv27 = memref.load %x[%xi27] : memref<20480xf32>
          %wv27 = memref.load %w[%wi27] : memref<2048000xf32>
          %sum27 = math.fma %xv27, %wv27, %sum26 : f32
          %first6 = arith.cmpi eq, %column24, %zero : index
          %bsel6 = arith.select %first6, %bv, %initial : f32
          %xi28 = arith.addi %x_step, %column28 : index
          %wi28 = arith.addi %w_step, %column28 : index
          %xv28 = memref.load %x[%xi28] : memref<20480xf32>
          %wv28 = memref.load %w[%wi28] : memref<2048000xf32>
          %sum28 = math.fma %xv28, %wv28, %acc7 : f32
          %xi29 = arith.addi %x_step, %column29 : index
          %wi29 = arith.addi %w_step, %column29 : index
          %xv29 = memref.load %x[%xi29] : memref<20480xf32>
          %wv29 = memref.load %w[%wi29] : memref<2048000xf32>
          %sum29 = math.fma %xv29, %wv29, %sum28 : f32
          %xi30 = arith.addi %x_step, %column30 : index
          %wi30 = arith.addi %w_step, %column30 : index
          %xv30 = memref.load %x[%xi30] : memref<20480xf32>
          %wv30 = memref.load %w[%wi30] : memref<2048000xf32>
          %sum30 = math.fma %xv30, %wv30, %sum29 : f32
          %xi31 = arith.addi %x_step, %column31 : index
          %wi31 = arith.addi %w_step, %column31 : index
          %xv31 = memref.load %x[%xi31] : memref<20480xf32>
          %wv31 = memref.load %w[%wi31] : memref<2048000xf32>
          %sum31 = math.fma %xv31, %wv31, %sum30 : f32
          %first7 = arith.cmpi eq, %column28, %zero : index
          %bsel7 = arith.select %first7, %bv, %initial : f32
          %xi32 = arith.addi %x_step, %column32 : index
          %wi32 = arith.addi %w_step, %column32 : index
          %xv32 = memref.load %x[%xi32] : memref<20480xf32>
          %wv32 = memref.load %w[%wi32] : memref<2048000xf32>
          %sum32 = math.fma %xv32, %wv32, %acc8 : f32
          %xi33 = arith.addi %x_step, %column33 : index
          %wi33 = arith.addi %w_step, %column33 : index
          %xv33 = memref.load %x[%xi33] : memref<20480xf32>
          %wv33 = memref.load %w[%wi33] : memref<2048000xf32>
          %sum33 = math.fma %xv33, %wv33, %sum32 : f32
          %xi34 = arith.addi %x_step, %column34 : index
          %wi34 = arith.addi %w_step, %column34 : index
          %xv34 = memref.load %x[%xi34] : memref<20480xf32>
          %wv34 = memref.load %w[%wi34] : memref<2048000xf32>
          %sum34 = math.fma %xv34, %wv34, %sum33 : f32
          %xi35 = arith.addi %x_step, %column35 : index
          %wi35 = arith.addi %w_step, %column35 : index
          %xv35 = memref.load %x[%xi35] : memref<20480xf32>
          %wv35 = memref.load %w[%wi35] : memref<2048000xf32>
          %sum35 = math.fma %xv35, %wv35, %sum34 : f32
          %first8 = arith.cmpi eq, %column32, %zero : index
          %bsel8 = arith.select %first8, %bv, %initial : f32
          %xi36 = arith.addi %x_step, %column36 : index
          %wi36 = arith.addi %w_step, %column36 : index
          %xv36 = memref.load %x[%xi36] : memref<20480xf32>
          %wv36 = memref.load %w[%wi36] : memref<2048000xf32>
          %sum36 = math.fma %xv36, %wv36, %acc9 : f32
          %xi37 = arith.addi %x_step, %column37 : index
          %wi37 = arith.addi %w_step, %column37 : index
          %xv37 = memref.load %x[%xi37] : memref<20480xf32>
          %wv37 = memref.load %w[%wi37] : memref<2048000xf32>
          %sum37 = math.fma %xv37, %wv37, %sum36 : f32
          %xi38 = arith.addi %x_step, %column38 : index
          %wi38 = arith.addi %w_step, %column38 : index
          %xv38 = memref.load %x[%xi38] : memref<20480xf32>
          %wv38 = memref.load %w[%wi38] : memref<2048000xf32>
          %sum38 = math.fma %xv38, %wv38, %sum37 : f32
          %xi39 = arith.addi %x_step, %column39 : index
          %wi39 = arith.addi %w_step, %column39 : index
          %xv39 = memref.load %x[%xi39] : memref<20480xf32>
          %wv39 = memref.load %w[%wi39] : memref<2048000xf32>
          %sum39 = math.fma %xv39, %wv39, %sum38 : f32
          %first9 = arith.cmpi eq, %column36, %zero : index
          %bsel9 = arith.select %first9, %bv, %initial : f32
          %xi40 = arith.addi %x_step, %column40 : index
          %wi40 = arith.addi %w_step, %column40 : index
          %xv40 = memref.load %x[%xi40] : memref<20480xf32>
          %wv40 = memref.load %w[%wi40] : memref<2048000xf32>
          %sum40 = math.fma %xv40, %wv40, %acc10 : f32
          %xi41 = arith.addi %x_step, %column41 : index
          %wi41 = arith.addi %w_step, %column41 : index
          %xv41 = memref.load %x[%xi41] : memref<20480xf32>
          %wv41 = memref.load %w[%wi41] : memref<2048000xf32>
          %sum41 = math.fma %xv41, %wv41, %sum40 : f32
          %xi42 = arith.addi %x_step, %column42 : index
          %wi42 = arith.addi %w_step, %column42 : index
          %xv42 = memref.load %x[%xi42] : memref<20480xf32>
          %wv42 = memref.load %w[%wi42] : memref<2048000xf32>
          %sum42 = math.fma %xv42, %wv42, %sum41 : f32
          %xi43 = arith.addi %x_step, %column43 : index
          %wi43 = arith.addi %w_step, %column43 : index
          %xv43 = memref.load %x[%xi43] : memref<20480xf32>
          %wv43 = memref.load %w[%wi43] : memref<2048000xf32>
          %sum43 = math.fma %xv43, %wv43, %sum42 : f32
          %first10 = arith.cmpi eq, %column40, %zero : index
          %bsel10 = arith.select %first10, %bv, %initial : f32
          %xi44 = arith.addi %x_step, %column44 : index
          %wi44 = arith.addi %w_step, %column44 : index
          %xv44 = memref.load %x[%xi44] : memref<20480xf32>
          %wv44 = memref.load %w[%wi44] : memref<2048000xf32>
          %sum44 = math.fma %xv44, %wv44, %acc11 : f32
          %xi45 = arith.addi %x_step, %column45 : index
          %wi45 = arith.addi %w_step, %column45 : index
          %xv45 = memref.load %x[%xi45] : memref<20480xf32>
          %wv45 = memref.load %w[%wi45] : memref<2048000xf32>
          %sum45 = math.fma %xv45, %wv45, %sum44 : f32
          %xi46 = arith.addi %x_step, %column46 : index
          %wi46 = arith.addi %w_step, %column46 : index
          %xv46 = memref.load %x[%xi46] : memref<20480xf32>
          %wv46 = memref.load %w[%wi46] : memref<2048000xf32>
          %sum46 = math.fma %xv46, %wv46, %sum45 : f32
          %xi47 = arith.addi %x_step, %column47 : index
          %wi47 = arith.addi %w_step, %column47 : index
          %xv47 = memref.load %x[%xi47] : memref<20480xf32>
          %wv47 = memref.load %w[%wi47] : memref<2048000xf32>
          %sum47 = math.fma %xv47, %wv47, %sum46 : f32
          %first11 = arith.cmpi eq, %column44, %zero : index
          %bsel11 = arith.select %first11, %bv, %initial : f32
          %xi48 = arith.addi %x_step, %column48 : index
          %wi48 = arith.addi %w_step, %column48 : index
          %xv48 = memref.load %x[%xi48] : memref<20480xf32>
          %wv48 = memref.load %w[%wi48] : memref<2048000xf32>
          %sum48 = math.fma %xv48, %wv48, %acc12 : f32
          %xi49 = arith.addi %x_step, %column49 : index
          %wi49 = arith.addi %w_step, %column49 : index
          %xv49 = memref.load %x[%xi49] : memref<20480xf32>
          %wv49 = memref.load %w[%wi49] : memref<2048000xf32>
          %sum49 = math.fma %xv49, %wv49, %sum48 : f32
          %xi50 = arith.addi %x_step, %column50 : index
          %wi50 = arith.addi %w_step, %column50 : index
          %xv50 = memref.load %x[%xi50] : memref<20480xf32>
          %wv50 = memref.load %w[%wi50] : memref<2048000xf32>
          %sum50 = math.fma %xv50, %wv50, %sum49 : f32
          %xi51 = arith.addi %x_step, %column51 : index
          %wi51 = arith.addi %w_step, %column51 : index
          %xv51 = memref.load %x[%xi51] : memref<20480xf32>
          %wv51 = memref.load %w[%wi51] : memref<2048000xf32>
          %sum51 = math.fma %xv51, %wv51, %sum50 : f32
          %first12 = arith.cmpi eq, %column48, %zero : index
          %bsel12 = arith.select %first12, %bv, %initial : f32
          %xi52 = arith.addi %x_step, %column52 : index
          %wi52 = arith.addi %w_step, %column52 : index
          %xv52 = memref.load %x[%xi52] : memref<20480xf32>
          %wv52 = memref.load %w[%wi52] : memref<2048000xf32>
          %sum52 = math.fma %xv52, %wv52, %acc13 : f32
          %xi53 = arith.addi %x_step, %column53 : index
          %wi53 = arith.addi %w_step, %column53 : index
          %xv53 = memref.load %x[%xi53] : memref<20480xf32>
          %wv53 = memref.load %w[%wi53] : memref<2048000xf32>
          %sum53 = math.fma %xv53, %wv53, %sum52 : f32
          %xi54 = arith.addi %x_step, %column54 : index
          %wi54 = arith.addi %w_step, %column54 : index
          %xv54 = memref.load %x[%xi54] : memref<20480xf32>
          %wv54 = memref.load %w[%wi54] : memref<2048000xf32>
          %sum54 = math.fma %xv54, %wv54, %sum53 : f32
          %xi55 = arith.addi %x_step, %column55 : index
          %wi55 = arith.addi %w_step, %column55 : index
          %xv55 = memref.load %x[%xi55] : memref<20480xf32>
          %wv55 = memref.load %w[%wi55] : memref<2048000xf32>
          %sum55 = math.fma %xv55, %wv55, %sum54 : f32
          %first13 = arith.cmpi eq, %column52, %zero : index
          %bsel13 = arith.select %first13, %bv, %initial : f32
          %xi56 = arith.addi %x_step, %column56 : index
          %wi56 = arith.addi %w_step, %column56 : index
          %xv56 = memref.load %x[%xi56] : memref<20480xf32>
          %wv56 = memref.load %w[%wi56] : memref<2048000xf32>
          %sum56 = math.fma %xv56, %wv56, %acc14 : f32
          %xi57 = arith.addi %x_step, %column57 : index
          %wi57 = arith.addi %w_step, %column57 : index
          %xv57 = memref.load %x[%xi57] : memref<20480xf32>
          %wv57 = memref.load %w[%wi57] : memref<2048000xf32>
          %sum57 = math.fma %xv57, %wv57, %sum56 : f32
          %xi58 = arith.addi %x_step, %column58 : index
          %wi58 = arith.addi %w_step, %column58 : index
          %xv58 = memref.load %x[%xi58] : memref<20480xf32>
          %wv58 = memref.load %w[%wi58] : memref<2048000xf32>
          %sum58 = math.fma %xv58, %wv58, %sum57 : f32
          %xi59 = arith.addi %x_step, %column59 : index
          %wi59 = arith.addi %w_step, %column59 : index
          %xv59 = memref.load %x[%xi59] : memref<20480xf32>
          %wv59 = memref.load %w[%wi59] : memref<2048000xf32>
          %sum59 = math.fma %xv59, %wv59, %sum58 : f32
          %first14 = arith.cmpi eq, %column56, %zero : index
          %bsel14 = arith.select %first14, %bv, %initial : f32
          %xi60 = arith.addi %x_step, %column60 : index
          %wi60 = arith.addi %w_step, %column60 : index
          %xv60 = memref.load %x[%xi60] : memref<20480xf32>
          %wv60 = memref.load %w[%wi60] : memref<2048000xf32>
          %sum60 = math.fma %xv60, %wv60, %acc15 : f32
          %xi61 = arith.addi %x_step, %column61 : index
          %wi61 = arith.addi %w_step, %column61 : index
          %xv61 = memref.load %x[%xi61] : memref<20480xf32>
          %wv61 = memref.load %w[%wi61] : memref<2048000xf32>
          %sum61 = math.fma %xv61, %wv61, %sum60 : f32
          %xi62 = arith.addi %x_step, %column62 : index
          %wi62 = arith.addi %w_step, %column62 : index
          %xv62 = memref.load %x[%xi62] : memref<20480xf32>
          %wv62 = memref.load %w[%wi62] : memref<2048000xf32>
          %sum62 = math.fma %xv62, %wv62, %sum61 : f32
          %xi63 = arith.addi %x_step, %column63 : index
          %wi63 = arith.addi %w_step, %column63 : index
          %xv63 = memref.load %x[%xi63] : memref<20480xf32>
          %wv63 = memref.load %w[%wi63] : memref<2048000xf32>
          %sum63 = math.fma %xv63, %wv63, %sum62 : f32
          %first15 = arith.cmpi eq, %column60, %zero : index
          %bsel15 = arith.select %first15, %bv, %initial : f32
          %xi64 = arith.addi %x_step, %column64 : index
          %wi64 = arith.addi %w_step, %column64 : index
          %xv64 = memref.load %x[%xi64] : memref<20480xf32>
          %wv64 = memref.load %w[%wi64] : memref<2048000xf32>
          %sum64 = math.fma %xv64, %wv64, %acc16 : f32
          %xi65 = arith.addi %x_step, %column65 : index
          %wi65 = arith.addi %w_step, %column65 : index
          %xv65 = memref.load %x[%xi65] : memref<20480xf32>
          %wv65 = memref.load %w[%wi65] : memref<2048000xf32>
          %sum65 = math.fma %xv65, %wv65, %sum64 : f32
          %xi66 = arith.addi %x_step, %column66 : index
          %wi66 = arith.addi %w_step, %column66 : index
          %xv66 = memref.load %x[%xi66] : memref<20480xf32>
          %wv66 = memref.load %w[%wi66] : memref<2048000xf32>
          %sum66 = math.fma %xv66, %wv66, %sum65 : f32
          %xi67 = arith.addi %x_step, %column67 : index
          %wi67 = arith.addi %w_step, %column67 : index
          %xv67 = memref.load %x[%xi67] : memref<20480xf32>
          %wv67 = memref.load %w[%wi67] : memref<2048000xf32>
          %sum67 = math.fma %xv67, %wv67, %sum66 : f32
          %first16 = arith.cmpi eq, %column64, %zero : index
          %bsel16 = arith.select %first16, %bv, %initial : f32
          %xi68 = arith.addi %x_step, %column68 : index
          %wi68 = arith.addi %w_step, %column68 : index
          %xv68 = memref.load %x[%xi68] : memref<20480xf32>
          %wv68 = memref.load %w[%wi68] : memref<2048000xf32>
          %sum68 = math.fma %xv68, %wv68, %acc17 : f32
          %xi69 = arith.addi %x_step, %column69 : index
          %wi69 = arith.addi %w_step, %column69 : index
          %xv69 = memref.load %x[%xi69] : memref<20480xf32>
          %wv69 = memref.load %w[%wi69] : memref<2048000xf32>
          %sum69 = math.fma %xv69, %wv69, %sum68 : f32
          %xi70 = arith.addi %x_step, %column70 : index
          %wi70 = arith.addi %w_step, %column70 : index
          %xv70 = memref.load %x[%xi70] : memref<20480xf32>
          %wv70 = memref.load %w[%wi70] : memref<2048000xf32>
          %sum70 = math.fma %xv70, %wv70, %sum69 : f32
          %xi71 = arith.addi %x_step, %column71 : index
          %wi71 = arith.addi %w_step, %column71 : index
          %xv71 = memref.load %x[%xi71] : memref<20480xf32>
          %wv71 = memref.load %w[%wi71] : memref<2048000xf32>
          %sum71 = math.fma %xv71, %wv71, %sum70 : f32
          %first17 = arith.cmpi eq, %column68, %zero : index
          %bsel17 = arith.select %first17, %bv, %initial : f32
          %xi72 = arith.addi %x_step, %column72 : index
          %wi72 = arith.addi %w_step, %column72 : index
          %xv72 = memref.load %x[%xi72] : memref<20480xf32>
          %wv72 = memref.load %w[%wi72] : memref<2048000xf32>
          %sum72 = math.fma %xv72, %wv72, %acc18 : f32
          %xi73 = arith.addi %x_step, %column73 : index
          %wi73 = arith.addi %w_step, %column73 : index
          %xv73 = memref.load %x[%xi73] : memref<20480xf32>
          %wv73 = memref.load %w[%wi73] : memref<2048000xf32>
          %sum73 = math.fma %xv73, %wv73, %sum72 : f32
          %xi74 = arith.addi %x_step, %column74 : index
          %wi74 = arith.addi %w_step, %column74 : index
          %xv74 = memref.load %x[%xi74] : memref<20480xf32>
          %wv74 = memref.load %w[%wi74] : memref<2048000xf32>
          %sum74 = math.fma %xv74, %wv74, %sum73 : f32
          %xi75 = arith.addi %x_step, %column75 : index
          %wi75 = arith.addi %w_step, %column75 : index
          %xv75 = memref.load %x[%xi75] : memref<20480xf32>
          %wv75 = memref.load %w[%wi75] : memref<2048000xf32>
          %sum75 = math.fma %xv75, %wv75, %sum74 : f32
          %first18 = arith.cmpi eq, %column72, %zero : index
          %bsel18 = arith.select %first18, %bv, %initial : f32
          %xi76 = arith.addi %x_step, %column76 : index
          %wi76 = arith.addi %w_step, %column76 : index
          %xv76 = memref.load %x[%xi76] : memref<20480xf32>
          %wv76 = memref.load %w[%wi76] : memref<2048000xf32>
          %sum76 = math.fma %xv76, %wv76, %acc19 : f32
          %xi77 = arith.addi %x_step, %column77 : index
          %wi77 = arith.addi %w_step, %column77 : index
          %xv77 = memref.load %x[%xi77] : memref<20480xf32>
          %wv77 = memref.load %w[%wi77] : memref<2048000xf32>
          %sum77 = math.fma %xv77, %wv77, %sum76 : f32
          %xi78 = arith.addi %x_step, %column78 : index
          %wi78 = arith.addi %w_step, %column78 : index
          %xv78 = memref.load %x[%xi78] : memref<20480xf32>
          %wv78 = memref.load %w[%wi78] : memref<2048000xf32>
          %sum78 = math.fma %xv78, %wv78, %sum77 : f32
          %xi79 = arith.addi %x_step, %column79 : index
          %wi79 = arith.addi %w_step, %column79 : index
          %xv79 = memref.load %x[%xi79] : memref<20480xf32>
          %wv79 = memref.load %w[%wi79] : memref<2048000xf32>
          %sum79 = math.fma %xv79, %wv79, %sum78 : f32
          %first19 = arith.cmpi eq, %column76, %zero : index
          %bsel19 = arith.select %first19, %bv, %initial : f32
          %xi80 = arith.addi %x_step, %column80 : index
          %wi80 = arith.addi %w_step, %column80 : index
          %xv80 = memref.load %x[%xi80] : memref<20480xf32>
          %wv80 = memref.load %w[%wi80] : memref<2048000xf32>
          %sum80 = math.fma %xv80, %wv80, %acc20 : f32
          %xi81 = arith.addi %x_step, %column81 : index
          %wi81 = arith.addi %w_step, %column81 : index
          %xv81 = memref.load %x[%xi81] : memref<20480xf32>
          %wv81 = memref.load %w[%wi81] : memref<2048000xf32>
          %sum81 = math.fma %xv81, %wv81, %sum80 : f32
          %xi82 = arith.addi %x_step, %column82 : index
          %wi82 = arith.addi %w_step, %column82 : index
          %xv82 = memref.load %x[%xi82] : memref<20480xf32>
          %wv82 = memref.load %w[%wi82] : memref<2048000xf32>
          %sum82 = math.fma %xv82, %wv82, %sum81 : f32
          %xi83 = arith.addi %x_step, %column83 : index
          %wi83 = arith.addi %w_step, %column83 : index
          %xv83 = memref.load %x[%xi83] : memref<20480xf32>
          %wv83 = memref.load %w[%wi83] : memref<2048000xf32>
          %sum83 = math.fma %xv83, %wv83, %sum82 : f32
          %first20 = arith.cmpi eq, %column80, %zero : index
          %bsel20 = arith.select %first20, %bv, %initial : f32
          %xi84 = arith.addi %x_step, %column84 : index
          %wi84 = arith.addi %w_step, %column84 : index
          %xv84 = memref.load %x[%xi84] : memref<20480xf32>
          %wv84 = memref.load %w[%wi84] : memref<2048000xf32>
          %sum84 = math.fma %xv84, %wv84, %acc21 : f32
          %xi85 = arith.addi %x_step, %column85 : index
          %wi85 = arith.addi %w_step, %column85 : index
          %xv85 = memref.load %x[%xi85] : memref<20480xf32>
          %wv85 = memref.load %w[%wi85] : memref<2048000xf32>
          %sum85 = math.fma %xv85, %wv85, %sum84 : f32
          %xi86 = arith.addi %x_step, %column86 : index
          %wi86 = arith.addi %w_step, %column86 : index
          %xv86 = memref.load %x[%xi86] : memref<20480xf32>
          %wv86 = memref.load %w[%wi86] : memref<2048000xf32>
          %sum86 = math.fma %xv86, %wv86, %sum85 : f32
          %xi87 = arith.addi %x_step, %column87 : index
          %wi87 = arith.addi %w_step, %column87 : index
          %xv87 = memref.load %x[%xi87] : memref<20480xf32>
          %wv87 = memref.load %w[%wi87] : memref<2048000xf32>
          %sum87 = math.fma %xv87, %wv87, %sum86 : f32
          %first21 = arith.cmpi eq, %column84, %zero : index
          %bsel21 = arith.select %first21, %bv, %initial : f32
          %xi88 = arith.addi %x_step, %column88 : index
          %wi88 = arith.addi %w_step, %column88 : index
          %xv88 = memref.load %x[%xi88] : memref<20480xf32>
          %wv88 = memref.load %w[%wi88] : memref<2048000xf32>
          %sum88 = math.fma %xv88, %wv88, %acc22 : f32
          %xi89 = arith.addi %x_step, %column89 : index
          %wi89 = arith.addi %w_step, %column89 : index
          %xv89 = memref.load %x[%xi89] : memref<20480xf32>
          %wv89 = memref.load %w[%wi89] : memref<2048000xf32>
          %sum89 = math.fma %xv89, %wv89, %sum88 : f32
          %xi90 = arith.addi %x_step, %column90 : index
          %wi90 = arith.addi %w_step, %column90 : index
          %xv90 = memref.load %x[%xi90] : memref<20480xf32>
          %wv90 = memref.load %w[%wi90] : memref<2048000xf32>
          %sum90 = math.fma %xv90, %wv90, %sum89 : f32
          %xi91 = arith.addi %x_step, %column91 : index
          %wi91 = arith.addi %w_step, %column91 : index
          %xv91 = memref.load %x[%xi91] : memref<20480xf32>
          %wv91 = memref.load %w[%wi91] : memref<2048000xf32>
          %sum91 = math.fma %xv91, %wv91, %sum90 : f32
          %first22 = arith.cmpi eq, %column88, %zero : index
          %bsel22 = arith.select %first22, %bv, %initial : f32
          %xi92 = arith.addi %x_step, %column92 : index
          %wi92 = arith.addi %w_step, %column92 : index
          %xv92 = memref.load %x[%xi92] : memref<20480xf32>
          %wv92 = memref.load %w[%wi92] : memref<2048000xf32>
          %sum92 = math.fma %xv92, %wv92, %acc23 : f32
          %xi93 = arith.addi %x_step, %column93 : index
          %wi93 = arith.addi %w_step, %column93 : index
          %xv93 = memref.load %x[%xi93] : memref<20480xf32>
          %wv93 = memref.load %w[%wi93] : memref<2048000xf32>
          %sum93 = math.fma %xv93, %wv93, %sum92 : f32
          %xi94 = arith.addi %x_step, %column94 : index
          %wi94 = arith.addi %w_step, %column94 : index
          %xv94 = memref.load %x[%xi94] : memref<20480xf32>
          %wv94 = memref.load %w[%wi94] : memref<2048000xf32>
          %sum94 = math.fma %xv94, %wv94, %sum93 : f32
          %xi95 = arith.addi %x_step, %column95 : index
          %wi95 = arith.addi %w_step, %column95 : index
          %xv95 = memref.load %x[%xi95] : memref<20480xf32>
          %wv95 = memref.load %w[%wi95] : memref<2048000xf32>
          %sum95 = math.fma %xv95, %wv95, %sum94 : f32
          %first23 = arith.cmpi eq, %column92, %zero : index
          %bsel23 = arith.select %first23, %bv, %initial : f32
          %xi96 = arith.addi %x_step, %column96 : index
          %wi96 = arith.addi %w_step, %column96 : index
          %xv96 = memref.load %x[%xi96] : memref<20480xf32>
          %wv96 = memref.load %w[%wi96] : memref<2048000xf32>
          %sum96 = math.fma %xv96, %wv96, %acc24 : f32
          %xi97 = arith.addi %x_step, %column97 : index
          %wi97 = arith.addi %w_step, %column97 : index
          %xv97 = memref.load %x[%xi97] : memref<20480xf32>
          %wv97 = memref.load %w[%wi97] : memref<2048000xf32>
          %sum97 = math.fma %xv97, %wv97, %sum96 : f32
          %xi98 = arith.addi %x_step, %column98 : index
          %wi98 = arith.addi %w_step, %column98 : index
          %xv98 = memref.load %x[%xi98] : memref<20480xf32>
          %wv98 = memref.load %w[%wi98] : memref<2048000xf32>
          %sum98 = math.fma %xv98, %wv98, %sum97 : f32
          %xi99 = arith.addi %x_step, %column99 : index
          %wi99 = arith.addi %w_step, %column99 : index
          %xv99 = memref.load %x[%xi99] : memref<20480xf32>
          %wv99 = memref.load %w[%wi99] : memref<2048000xf32>
          %sum99 = math.fma %xv99, %wv99, %sum98 : f32
          %first24 = arith.cmpi eq, %column96, %zero : index
          %bsel24 = arith.select %first24, %bv, %initial : f32
          %xi100 = arith.addi %x_step, %column100 : index
          %wi100 = arith.addi %w_step, %column100 : index
          %xv100 = memref.load %x[%xi100] : memref<20480xf32>
          %wv100 = memref.load %w[%wi100] : memref<2048000xf32>
          %sum100 = math.fma %xv100, %wv100, %acc25 : f32
          %xi101 = arith.addi %x_step, %column101 : index
          %wi101 = arith.addi %w_step, %column101 : index
          %xv101 = memref.load %x[%xi101] : memref<20480xf32>
          %wv101 = memref.load %w[%wi101] : memref<2048000xf32>
          %sum101 = math.fma %xv101, %wv101, %sum100 : f32
          %xi102 = arith.addi %x_step, %column102 : index
          %wi102 = arith.addi %w_step, %column102 : index
          %xv102 = memref.load %x[%xi102] : memref<20480xf32>
          %wv102 = memref.load %w[%wi102] : memref<2048000xf32>
          %sum102 = math.fma %xv102, %wv102, %sum101 : f32
          %xi103 = arith.addi %x_step, %column103 : index
          %wi103 = arith.addi %w_step, %column103 : index
          %xv103 = memref.load %x[%xi103] : memref<20480xf32>
          %wv103 = memref.load %w[%wi103] : memref<2048000xf32>
          %sum103 = math.fma %xv103, %wv103, %sum102 : f32
          %first25 = arith.cmpi eq, %column100, %zero : index
          %bsel25 = arith.select %first25, %bv, %initial : f32
          %xi104 = arith.addi %x_step, %column104 : index
          %wi104 = arith.addi %w_step, %column104 : index
          %xv104 = memref.load %x[%xi104] : memref<20480xf32>
          %wv104 = memref.load %w[%wi104] : memref<2048000xf32>
          %sum104 = math.fma %xv104, %wv104, %acc26 : f32
          %xi105 = arith.addi %x_step, %column105 : index
          %wi105 = arith.addi %w_step, %column105 : index
          %xv105 = memref.load %x[%xi105] : memref<20480xf32>
          %wv105 = memref.load %w[%wi105] : memref<2048000xf32>
          %sum105 = math.fma %xv105, %wv105, %sum104 : f32
          %xi106 = arith.addi %x_step, %column106 : index
          %wi106 = arith.addi %w_step, %column106 : index
          %xv106 = memref.load %x[%xi106] : memref<20480xf32>
          %wv106 = memref.load %w[%wi106] : memref<2048000xf32>
          %sum106 = math.fma %xv106, %wv106, %sum105 : f32
          %xi107 = arith.addi %x_step, %column107 : index
          %wi107 = arith.addi %w_step, %column107 : index
          %xv107 = memref.load %x[%xi107] : memref<20480xf32>
          %wv107 = memref.load %w[%wi107] : memref<2048000xf32>
          %sum107 = math.fma %xv107, %wv107, %sum106 : f32
          %first26 = arith.cmpi eq, %column104, %zero : index
          %bsel26 = arith.select %first26, %bv, %initial : f32
          %xi108 = arith.addi %x_step, %column108 : index
          %wi108 = arith.addi %w_step, %column108 : index
          %xv108 = memref.load %x[%xi108] : memref<20480xf32>
          %wv108 = memref.load %w[%wi108] : memref<2048000xf32>
          %sum108 = math.fma %xv108, %wv108, %acc27 : f32
          %xi109 = arith.addi %x_step, %column109 : index
          %wi109 = arith.addi %w_step, %column109 : index
          %xv109 = memref.load %x[%xi109] : memref<20480xf32>
          %wv109 = memref.load %w[%wi109] : memref<2048000xf32>
          %sum109 = math.fma %xv109, %wv109, %sum108 : f32
          %xi110 = arith.addi %x_step, %column110 : index
          %wi110 = arith.addi %w_step, %column110 : index
          %xv110 = memref.load %x[%xi110] : memref<20480xf32>
          %wv110 = memref.load %w[%wi110] : memref<2048000xf32>
          %sum110 = math.fma %xv110, %wv110, %sum109 : f32
          %xi111 = arith.addi %x_step, %column111 : index
          %wi111 = arith.addi %w_step, %column111 : index
          %xv111 = memref.load %x[%xi111] : memref<20480xf32>
          %wv111 = memref.load %w[%wi111] : memref<2048000xf32>
          %sum111 = math.fma %xv111, %wv111, %sum110 : f32
          %first27 = arith.cmpi eq, %column108, %zero : index
          %bsel27 = arith.select %first27, %bv, %initial : f32
          %xi112 = arith.addi %x_step, %column112 : index
          %wi112 = arith.addi %w_step, %column112 : index
          %xv112 = memref.load %x[%xi112] : memref<20480xf32>
          %wv112 = memref.load %w[%wi112] : memref<2048000xf32>
          %sum112 = math.fma %xv112, %wv112, %acc28 : f32
          %xi113 = arith.addi %x_step, %column113 : index
          %wi113 = arith.addi %w_step, %column113 : index
          %xv113 = memref.load %x[%xi113] : memref<20480xf32>
          %wv113 = memref.load %w[%wi113] : memref<2048000xf32>
          %sum113 = math.fma %xv113, %wv113, %sum112 : f32
          %xi114 = arith.addi %x_step, %column114 : index
          %wi114 = arith.addi %w_step, %column114 : index
          %xv114 = memref.load %x[%xi114] : memref<20480xf32>
          %wv114 = memref.load %w[%wi114] : memref<2048000xf32>
          %sum114 = math.fma %xv114, %wv114, %sum113 : f32
          %xi115 = arith.addi %x_step, %column115 : index
          %wi115 = arith.addi %w_step, %column115 : index
          %xv115 = memref.load %x[%xi115] : memref<20480xf32>
          %wv115 = memref.load %w[%wi115] : memref<2048000xf32>
          %sum115 = math.fma %xv115, %wv115, %sum114 : f32
          %first28 = arith.cmpi eq, %column112, %zero : index
          %bsel28 = arith.select %first28, %bv, %initial : f32
          %xi116 = arith.addi %x_step, %column116 : index
          %wi116 = arith.addi %w_step, %column116 : index
          %xv116 = memref.load %x[%xi116] : memref<20480xf32>
          %wv116 = memref.load %w[%wi116] : memref<2048000xf32>
          %sum116 = math.fma %xv116, %wv116, %acc29 : f32
          %xi117 = arith.addi %x_step, %column117 : index
          %wi117 = arith.addi %w_step, %column117 : index
          %xv117 = memref.load %x[%xi117] : memref<20480xf32>
          %wv117 = memref.load %w[%wi117] : memref<2048000xf32>
          %sum117 = math.fma %xv117, %wv117, %sum116 : f32
          %xi118 = arith.addi %x_step, %column118 : index
          %wi118 = arith.addi %w_step, %column118 : index
          %xv118 = memref.load %x[%xi118] : memref<20480xf32>
          %wv118 = memref.load %w[%wi118] : memref<2048000xf32>
          %sum118 = math.fma %xv118, %wv118, %sum117 : f32
          %xi119 = arith.addi %x_step, %column119 : index
          %wi119 = arith.addi %w_step, %column119 : index
          %xv119 = memref.load %x[%xi119] : memref<20480xf32>
          %wv119 = memref.load %w[%wi119] : memref<2048000xf32>
          %sum119 = math.fma %xv119, %wv119, %sum118 : f32
          %first29 = arith.cmpi eq, %column116, %zero : index
          %bsel29 = arith.select %first29, %bv, %initial : f32
          %xi120 = arith.addi %x_step, %column120 : index
          %wi120 = arith.addi %w_step, %column120 : index
          %xv120 = memref.load %x[%xi120] : memref<20480xf32>
          %wv120 = memref.load %w[%wi120] : memref<2048000xf32>
          %sum120 = math.fma %xv120, %wv120, %acc30 : f32
          %xi121 = arith.addi %x_step, %column121 : index
          %wi121 = arith.addi %w_step, %column121 : index
          %xv121 = memref.load %x[%xi121] : memref<20480xf32>
          %wv121 = memref.load %w[%wi121] : memref<2048000xf32>
          %sum121 = math.fma %xv121, %wv121, %sum120 : f32
          %xi122 = arith.addi %x_step, %column122 : index
          %wi122 = arith.addi %w_step, %column122 : index
          %xv122 = memref.load %x[%xi122] : memref<20480xf32>
          %wv122 = memref.load %w[%wi122] : memref<2048000xf32>
          %sum122 = math.fma %xv122, %wv122, %sum121 : f32
          %xi123 = arith.addi %x_step, %column123 : index
          %wi123 = arith.addi %w_step, %column123 : index
          %xv123 = memref.load %x[%xi123] : memref<20480xf32>
          %wv123 = memref.load %w[%wi123] : memref<2048000xf32>
          %sum123 = math.fma %xv123, %wv123, %sum122 : f32
          %first30 = arith.cmpi eq, %column120, %zero : index
          %bsel30 = arith.select %first30, %bv, %initial : f32
          %xi124 = arith.addi %x_step, %column124 : index
          %wi124 = arith.addi %w_step, %column124 : index
          %xv124 = memref.load %x[%xi124] : memref<20480xf32>
          %wv124 = memref.load %w[%wi124] : memref<2048000xf32>
          %sum124 = math.fma %xv124, %wv124, %acc31 : f32
          %xi125 = arith.addi %x_step, %column125 : index
          %wi125 = arith.addi %w_step, %column125 : index
          %xv125 = memref.load %x[%xi125] : memref<20480xf32>
          %wv125 = memref.load %w[%wi125] : memref<2048000xf32>
          %sum125 = math.fma %xv125, %wv125, %sum124 : f32
          %xi126 = arith.addi %x_step, %column126 : index
          %wi126 = arith.addi %w_step, %column126 : index
          %xv126 = memref.load %x[%xi126] : memref<20480xf32>
          %wv126 = memref.load %w[%wi126] : memref<2048000xf32>
          %sum126 = math.fma %xv126, %wv126, %sum125 : f32
          %xi127 = arith.addi %x_step, %column127 : index
          %wi127 = arith.addi %w_step, %column127 : index
          %xv127 = memref.load %x[%xi127] : memref<20480xf32>
          %wv127 = memref.load %w[%wi127] : memref<2048000xf32>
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
