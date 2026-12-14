module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s626: memref<1505280xf32>, %s0: memref<9408xf32>, %s316: memref<1xi64>, %s319: memref<1xi64>, %s322: memref<1xi64>, %s325: memref<1xi64>, %s328: memref<1xi64>, %s331: memref<1xi64>, %s334: memref<1xi64>, %s337: memref<1xi64>, %s340: memref<1xi64>, %s343: memref<1xi64>, %s346: memref<1xi64>, %s349: memref<1xi64>, %s352: memref<1xi64>, %s355: memref<1xi64>, %s358: memref<1xi64>, %s361: memref<1xi64>, %s364: memref<1xi64>, %s367: memref<1xi64>, %s370: memref<1xi64>, %s373: memref<1xi64>, %s376: memref<1xi64>, %s379: memref<1xi64>, %s382: memref<1xi64>, %s385: memref<1xi64>, %s388: memref<1xi64>, %s391: memref<1xi64>, %s394: memref<1xi64>, %s397: memref<1xi64>, %s400: memref<1xi64>, %s403: memref<1xi64>, %s406: memref<1xi64>, %s409: memref<1xi64>, %s412: memref<1xi64>, %s415: memref<1xi64>, %s418: memref<1xi64>, %s421: memref<1xi64>, %s424: memref<1xi64>, %s427: memref<1xi64>, %s430: memref<1xi64>, %s433: memref<1xi64>, %s436: memref<1xi64>, %s439: memref<1xi64>, %s442: memref<1xi64>, %s445: memref<1xi64>, %s448: memref<1xi64>, %s451: memref<1xi64>, %s454: memref<1xi64>, %s457: memref<1xi64>, %s460: memref<1xi64>, %s463: memref<1xi64>, %s466: memref<1xi64>, %s469: memref<1xi64>, %s472: memref<1xi64>, %s475: memref<1xi64>, %s478: memref<1xi64>, %s481: memref<1xi64>, %s484: memref<1xi64>, %s487: memref<1xi64>, %s490: memref<1xi64>, %s493: memref<1xi64>, %s496: memref<1xi64>, %s499: memref<1xi64>, %s502: memref<1xi64>, %s505: memref<1xi64>, %s508: memref<1xi64>, %s511: memref<1xi64>, %s514: memref<1xi64>, %s517: memref<1xi64>, %s520: memref<1xi64>, %s523: memref<1xi64>, %s526: memref<1xi64>, %s529: memref<1xi64>, %s532: memref<1xi64>, %s535: memref<1xi64>, %s538: memref<1xi64>, %s541: memref<1xi64>, %s544: memref<1xi64>, %s547: memref<1xi64>, %s550: memref<1xi64>, %s553: memref<1xi64>, %s556: memref<1xi64>, %s559: memref<1xi64>, %s562: memref<1xi64>, %s565: memref<1xi64>, %s568: memref<1xi64>, %s571: memref<1xi64>, %s574: memref<1xi64>, %s577: memref<1xi64>, %s580: memref<1xi64>, %s583: memref<1xi64>, %s586: memref<1xi64>, %s589: memref<1xi64>, %s592: memref<1xi64>, %s595: memref<1xi64>, %s598: memref<1xi64>, %s601: memref<1xi64>, %s604: memref<1xi64>, %s607: memref<1xi64>, %s610: memref<1xi64>, %s613: memref<1xi64>, %s616: memref<1xi64>, %s619: memref<1xi64>, %s622: memref<1xi64>, %s625: memref<1xi64>, %s314: memref<64xf32>, %s315: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %s632: memref<2007040xf32>, %s3: memref<4096xf32>, %s317: memref<64xf32>, %s318: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %s636: memref<2007040xf32>, %s6: memref<36864xf32>, %s320: memref<64xf32>, %s321: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %s641: memref<2007040xf32>, %s9: memref<16384xf32>, %s323: memref<256xf32>, %s324: memref<256xf32>, %s10: memref<256xf32>, %s11: memref<256xf32>, %s646: memref<8028160xf32>, %s12: memref<16384xf32>, %s326: memref<256xf32>, %s327: memref<256xf32>, %s13: memref<256xf32>, %s14: memref<256xf32>, %s15: memref<16384xf32>, %s329: memref<64xf32>, %s330: memref<64xf32>, %s16: memref<64xf32>, %s17: memref<64xf32>, %s656: memref<2007040xf32>, %s18: memref<36864xf32>, %s332: memref<64xf32>, %s333: memref<64xf32>, %s19: memref<64xf32>, %s20: memref<64xf32>, %s661: memref<2007040xf32>, %s21: memref<16384xf32>, %s335: memref<256xf32>, %s336: memref<256xf32>, %s22: memref<256xf32>, %s23: memref<256xf32>, %s666: memref<8028160xf32>, %s24: memref<16384xf32>, %s338: memref<64xf32>, %s339: memref<64xf32>, %s25: memref<64xf32>, %s26: memref<64xf32>, %s671: memref<2007040xf32>, %s27: memref<36864xf32>, %s341: memref<64xf32>, %s342: memref<64xf32>, %s28: memref<64xf32>, %s29: memref<64xf32>, %s676: memref<2007040xf32>, %s30: memref<16384xf32>, %s344: memref<256xf32>, %s345: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %s681: memref<8028160xf32>, %s33: memref<32768xf32>, %s347: memref<128xf32>, %s348: memref<128xf32>, %s34: memref<128xf32>, %s35: memref<128xf32>, %ws_conv_col_9142272_s52: memref<9142272xf32>, %s36: memref<147456xf32>, %s350: memref<128xf32>, %s351: memref<128xf32>, %s37: memref<128xf32>, %s38: memref<128xf32>, %s691: memref<1003520xf32>, %s39: memref<65536xf32>, %s353: memref<512xf32>, %s354: memref<512xf32>, %s40: memref<512xf32>, %s41: memref<512xf32>, %s696: memref<4014080xf32>, %ws_conv_col_2031616_s59: memref<2031616xf32>, %s42: memref<131072xf32>, %s356: memref<512xf32>, %s357: memref<512xf32>, %s43: memref<512xf32>, %s44: memref<512xf32>, %s45: memref<65536xf32>, %s359: memref<128xf32>, %s360: memref<128xf32>, %s46: memref<128xf32>, %s47: memref<128xf32>, %s706: memref<1003520xf32>, %s48: memref<147456xf32>, %s362: memref<128xf32>, %s363: memref<128xf32>, %s49: memref<128xf32>, %s50: memref<128xf32>, %s711: memref<1003520xf32>, %s51: memref<65536xf32>, %s365: memref<512xf32>, %s366: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s716: memref<4014080xf32>, %s54: memref<65536xf32>, %s368: memref<128xf32>, %s369: memref<128xf32>, %s55: memref<128xf32>, %s56: memref<128xf32>, %s721: memref<1003520xf32>, %s57: memref<147456xf32>, %s371: memref<128xf32>, %s372: memref<128xf32>, %s58: memref<128xf32>, %s59: memref<128xf32>, %s726: memref<1003520xf32>, %s60: memref<65536xf32>, %s374: memref<512xf32>, %s375: memref<512xf32>, %s61: memref<512xf32>, %s62: memref<512xf32>, %s731: memref<4014080xf32>, %s63: memref<65536xf32>, %s377: memref<128xf32>, %s378: memref<128xf32>, %s64: memref<128xf32>, %s65: memref<128xf32>, %s736: memref<1003520xf32>, %s66: memref<147456xf32>, %s380: memref<128xf32>, %s381: memref<128xf32>, %s67: memref<128xf32>, %s68: memref<128xf32>, %s741: memref<1003520xf32>, %s69: memref<65536xf32>, %s383: memref<512xf32>, %s384: memref<512xf32>, %s70: memref<512xf32>, %s71: memref<512xf32>, %s746: memref<4014080xf32>, %s72: memref<131072xf32>, %s386: memref<256xf32>, %s387: memref<256xf32>, %s73: memref<256xf32>, %s74: memref<256xf32>, %ws_conv_col_4718592_s107: memref<4718592xf32>, %s75: memref<589824xf32>, %s389: memref<256xf32>, %s390: memref<256xf32>, %s76: memref<256xf32>, %s77: memref<256xf32>, %s756: memref<501760xf32>, %s78: memref<262144xf32>, %s392: memref<1024xf32>, %s393: memref<1024xf32>, %s79: memref<1024xf32>, %s80: memref<1024xf32>, %s761: memref<2007040xf32>, %ws_conv_col_1048576_s114: memref<1048576xf32>, %s81: memref<524288xf32>, %s395: memref<1024xf32>, %s396: memref<1024xf32>, %s82: memref<1024xf32>, %s83: memref<1024xf32>, %s84: memref<262144xf32>, %s398: memref<256xf32>, %s399: memref<256xf32>, %s85: memref<256xf32>, %s86: memref<256xf32>, %ws_conv_col_4718592_s123: memref<4718592xf32>, %s87: memref<589824xf32>, %s401: memref<256xf32>, %s402: memref<256xf32>, %s88: memref<256xf32>, %s89: memref<256xf32>, %s776: memref<501760xf32>, %s90: memref<262144xf32>, %s404: memref<1024xf32>, %s405: memref<1024xf32>, %s91: memref<1024xf32>, %s92: memref<1024xf32>, %s781: memref<2007040xf32>, %s93: memref<262144xf32>, %s407: memref<256xf32>, %s408: memref<256xf32>, %s94: memref<256xf32>, %s95: memref<256xf32>, %ws_conv_col_4718592_s136: memref<4718592xf32>, %s96: memref<589824xf32>, %s410: memref<256xf32>, %s411: memref<256xf32>, %s97: memref<256xf32>, %s98: memref<256xf32>, %s791: memref<501760xf32>, %s99: memref<262144xf32>, %s413: memref<1024xf32>, %s414: memref<1024xf32>, %s100: memref<1024xf32>, %s101: memref<1024xf32>, %s796: memref<2007040xf32>, %s102: memref<262144xf32>, %s416: memref<256xf32>, %s417: memref<256xf32>, %s103: memref<256xf32>, %s104: memref<256xf32>, %ws_conv_col_4718592_s149: memref<4718592xf32>, %s105: memref<589824xf32>, %s419: memref<256xf32>, %s420: memref<256xf32>, %s106: memref<256xf32>, %s107: memref<256xf32>, %s806: memref<501760xf32>, %s108: memref<262144xf32>, %s422: memref<1024xf32>, %s423: memref<1024xf32>, %s109: memref<1024xf32>, %s110: memref<1024xf32>, %s811: memref<2007040xf32>, %s111: memref<262144xf32>, %s425: memref<256xf32>, %s426: memref<256xf32>, %s112: memref<256xf32>, %s113: memref<256xf32>, %ws_conv_col_4718592_s162: memref<4718592xf32>, %s114: memref<589824xf32>, %s428: memref<256xf32>, %s429: memref<256xf32>, %s115: memref<256xf32>, %s116: memref<256xf32>, %s821: memref<501760xf32>, %s117: memref<262144xf32>, %s431: memref<1024xf32>, %s432: memref<1024xf32>, %s118: memref<1024xf32>, %s119: memref<1024xf32>, %s826: memref<2007040xf32>, %s120: memref<262144xf32>, %s434: memref<256xf32>, %s435: memref<256xf32>, %s121: memref<256xf32>, %s122: memref<256xf32>, %ws_conv_col_4718592_s175: memref<4718592xf32>, %s123: memref<589824xf32>, %s437: memref<256xf32>, %s438: memref<256xf32>, %s124: memref<256xf32>, %s125: memref<256xf32>, %s836: memref<501760xf32>, %s126: memref<262144xf32>, %s440: memref<1024xf32>, %s441: memref<1024xf32>, %s127: memref<1024xf32>, %s128: memref<1024xf32>, %s841: memref<2007040xf32>, %s129: memref<262144xf32>, %s443: memref<256xf32>, %s444: memref<256xf32>, %s130: memref<256xf32>, %s131: memref<256xf32>, %ws_conv_col_4718592_s188: memref<4718592xf32>, %s132: memref<589824xf32>, %s446: memref<256xf32>, %s447: memref<256xf32>, %s133: memref<256xf32>, %s134: memref<256xf32>, %s851: memref<501760xf32>, %s135: memref<262144xf32>, %s449: memref<1024xf32>, %s450: memref<1024xf32>, %s136: memref<1024xf32>, %s137: memref<1024xf32>, %s856: memref<2007040xf32>, %s138: memref<262144xf32>, %s452: memref<256xf32>, %s453: memref<256xf32>, %s139: memref<256xf32>, %s140: memref<256xf32>, %ws_conv_col_4718592_s201: memref<4718592xf32>, %s141: memref<589824xf32>, %s455: memref<256xf32>, %s456: memref<256xf32>, %s142: memref<256xf32>, %s143: memref<256xf32>, %s866: memref<501760xf32>, %s144: memref<262144xf32>, %s458: memref<1024xf32>, %s459: memref<1024xf32>, %s145: memref<1024xf32>, %s146: memref<1024xf32>, %s871: memref<2007040xf32>, %s147: memref<262144xf32>, %s461: memref<256xf32>, %s462: memref<256xf32>, %s148: memref<256xf32>, %s149: memref<256xf32>, %ws_conv_col_4718592_s214: memref<4718592xf32>, %s150: memref<589824xf32>, %s464: memref<256xf32>, %s465: memref<256xf32>, %s151: memref<256xf32>, %s152: memref<256xf32>, %s881: memref<501760xf32>, %s153: memref<262144xf32>, %s467: memref<1024xf32>, %s468: memref<1024xf32>, %s154: memref<1024xf32>, %s155: memref<1024xf32>, %s886: memref<2007040xf32>, %s156: memref<262144xf32>, %s470: memref<256xf32>, %s471: memref<256xf32>, %s157: memref<256xf32>, %s158: memref<256xf32>, %ws_conv_col_4718592_s227: memref<4718592xf32>, %s159: memref<589824xf32>, %s473: memref<256xf32>, %s474: memref<256xf32>, %s160: memref<256xf32>, %s161: memref<256xf32>, %s896: memref<501760xf32>, %s162: memref<262144xf32>, %s476: memref<1024xf32>, %s477: memref<1024xf32>, %s163: memref<1024xf32>, %s164: memref<1024xf32>, %s901: memref<2007040xf32>, %s165: memref<262144xf32>, %s479: memref<256xf32>, %s480: memref<256xf32>, %s166: memref<256xf32>, %s167: memref<256xf32>, %ws_conv_col_4718592_s240: memref<4718592xf32>, %s168: memref<589824xf32>, %s482: memref<256xf32>, %s483: memref<256xf32>, %s169: memref<256xf32>, %s170: memref<256xf32>, %s911: memref<501760xf32>, %s171: memref<262144xf32>, %s485: memref<1024xf32>, %s486: memref<1024xf32>, %s172: memref<1024xf32>, %s173: memref<1024xf32>, %s916: memref<2007040xf32>, %s174: memref<262144xf32>, %s488: memref<256xf32>, %s489: memref<256xf32>, %s175: memref<256xf32>, %s176: memref<256xf32>, %ws_conv_col_4718592_s253: memref<4718592xf32>, %s177: memref<589824xf32>, %s491: memref<256xf32>, %s492: memref<256xf32>, %s178: memref<256xf32>, %s179: memref<256xf32>, %s926: memref<501760xf32>, %s180: memref<262144xf32>, %s494: memref<1024xf32>, %s495: memref<1024xf32>, %s181: memref<1024xf32>, %s182: memref<1024xf32>, %s931: memref<2007040xf32>, %s183: memref<262144xf32>, %s497: memref<256xf32>, %s498: memref<256xf32>, %s184: memref<256xf32>, %s185: memref<256xf32>, %ws_conv_col_4718592_s266: memref<4718592xf32>, %s186: memref<589824xf32>, %s500: memref<256xf32>, %s501: memref<256xf32>, %s187: memref<256xf32>, %s188: memref<256xf32>, %s941: memref<501760xf32>, %s189: memref<262144xf32>, %s503: memref<1024xf32>, %s504: memref<1024xf32>, %s190: memref<1024xf32>, %s191: memref<1024xf32>, %s946: memref<2007040xf32>, %s192: memref<262144xf32>, %s506: memref<256xf32>, %s507: memref<256xf32>, %s193: memref<256xf32>, %s194: memref<256xf32>, %ws_conv_col_4718592_s279: memref<4718592xf32>, %s195: memref<589824xf32>, %s509: memref<256xf32>, %s510: memref<256xf32>, %s196: memref<256xf32>, %s197: memref<256xf32>, %s956: memref<501760xf32>, %s198: memref<262144xf32>, %s512: memref<1024xf32>, %s513: memref<1024xf32>, %s199: memref<1024xf32>, %s200: memref<1024xf32>, %s961: memref<2007040xf32>, %s201: memref<262144xf32>, %s515: memref<256xf32>, %s516: memref<256xf32>, %s202: memref<256xf32>, %s203: memref<256xf32>, %ws_conv_col_4718592_s292: memref<4718592xf32>, %s204: memref<589824xf32>, %s518: memref<256xf32>, %s519: memref<256xf32>, %s205: memref<256xf32>, %s206: memref<256xf32>, %s971: memref<501760xf32>, %s207: memref<262144xf32>, %s521: memref<1024xf32>, %s522: memref<1024xf32>, %s208: memref<1024xf32>, %s209: memref<1024xf32>, %s976: memref<2007040xf32>, %s210: memref<262144xf32>, %s524: memref<256xf32>, %s525: memref<256xf32>, %s211: memref<256xf32>, %s212: memref<256xf32>, %ws_conv_col_4718592_s305: memref<4718592xf32>, %s213: memref<589824xf32>, %s527: memref<256xf32>, %s528: memref<256xf32>, %s214: memref<256xf32>, %s215: memref<256xf32>, %s986: memref<501760xf32>, %s216: memref<262144xf32>, %s530: memref<1024xf32>, %s531: memref<1024xf32>, %s217: memref<1024xf32>, %s218: memref<1024xf32>, %s991: memref<2007040xf32>, %s219: memref<262144xf32>, %s533: memref<256xf32>, %s534: memref<256xf32>, %s220: memref<256xf32>, %s221: memref<256xf32>, %ws_conv_col_4718592_s318: memref<4718592xf32>, %s222: memref<589824xf32>, %s536: memref<256xf32>, %s537: memref<256xf32>, %s223: memref<256xf32>, %s224: memref<256xf32>, %s1001: memref<501760xf32>, %s225: memref<262144xf32>, %s539: memref<1024xf32>, %s540: memref<1024xf32>, %s226: memref<1024xf32>, %s227: memref<1024xf32>, %s1006: memref<2007040xf32>, %s228: memref<262144xf32>, %s542: memref<256xf32>, %s543: memref<256xf32>, %s229: memref<256xf32>, %s230: memref<256xf32>, %ws_conv_col_4718592_s331: memref<4718592xf32>, %s231: memref<589824xf32>, %s545: memref<256xf32>, %s546: memref<256xf32>, %s232: memref<256xf32>, %s233: memref<256xf32>, %s1016: memref<501760xf32>, %s234: memref<262144xf32>, %s548: memref<1024xf32>, %s549: memref<1024xf32>, %s235: memref<1024xf32>, %s236: memref<1024xf32>, %s1021: memref<2007040xf32>, %s237: memref<262144xf32>, %s551: memref<256xf32>, %s552: memref<256xf32>, %s238: memref<256xf32>, %s239: memref<256xf32>, %ws_conv_col_4718592_s344: memref<4718592xf32>, %s240: memref<589824xf32>, %s554: memref<256xf32>, %s555: memref<256xf32>, %s241: memref<256xf32>, %s242: memref<256xf32>, %s1031: memref<501760xf32>, %s243: memref<262144xf32>, %s557: memref<1024xf32>, %s558: memref<1024xf32>, %s244: memref<1024xf32>, %s245: memref<1024xf32>, %s1036: memref<2007040xf32>, %s246: memref<262144xf32>, %s560: memref<256xf32>, %s561: memref<256xf32>, %s247: memref<256xf32>, %s248: memref<256xf32>, %ws_conv_col_4718592_s357: memref<4718592xf32>, %s249: memref<589824xf32>, %s563: memref<256xf32>, %s564: memref<256xf32>, %s250: memref<256xf32>, %s251: memref<256xf32>, %s1046: memref<501760xf32>, %s252: memref<262144xf32>, %s566: memref<1024xf32>, %s567: memref<1024xf32>, %s253: memref<1024xf32>, %s254: memref<1024xf32>, %s1051: memref<2007040xf32>, %s255: memref<262144xf32>, %s569: memref<256xf32>, %s570: memref<256xf32>, %s256: memref<256xf32>, %s257: memref<256xf32>, %ws_conv_col_4718592_s370: memref<4718592xf32>, %s258: memref<589824xf32>, %s572: memref<256xf32>, %s573: memref<256xf32>, %s259: memref<256xf32>, %s260: memref<256xf32>, %s1061: memref<501760xf32>, %s261: memref<262144xf32>, %s575: memref<1024xf32>, %s576: memref<1024xf32>, %s262: memref<1024xf32>, %s263: memref<1024xf32>, %s1066: memref<2007040xf32>, %s264: memref<262144xf32>, %s578: memref<256xf32>, %s579: memref<256xf32>, %s265: memref<256xf32>, %s266: memref<256xf32>, %ws_conv_col_4718592_s383: memref<4718592xf32>, %s267: memref<589824xf32>, %s581: memref<256xf32>, %s582: memref<256xf32>, %s268: memref<256xf32>, %s269: memref<256xf32>, %s1076: memref<501760xf32>, %s270: memref<262144xf32>, %s584: memref<1024xf32>, %s585: memref<1024xf32>, %s271: memref<1024xf32>, %s272: memref<1024xf32>, %s1081: memref<2007040xf32>, %s273: memref<262144xf32>, %s587: memref<256xf32>, %s588: memref<256xf32>, %s274: memref<256xf32>, %s275: memref<256xf32>, %ws_conv_col_4718592_s396: memref<4718592xf32>, %s276: memref<589824xf32>, %s590: memref<256xf32>, %s591: memref<256xf32>, %s277: memref<256xf32>, %s278: memref<256xf32>, %s1091: memref<501760xf32>, %s279: memref<262144xf32>, %s593: memref<1024xf32>, %s594: memref<1024xf32>, %s280: memref<1024xf32>, %s281: memref<1024xf32>, %s1096: memref<2007040xf32>, %s282: memref<524288xf32>, %s596: memref<512xf32>, %s597: memref<512xf32>, %s283: memref<512xf32>, %s284: memref<512xf32>, %ws_conv_col_2359296_s409: memref<2359296xf32>, %s285: memref<2359296xf32>, %s599: memref<512xf32>, %s600: memref<512xf32>, %s286: memref<512xf32>, %s287: memref<512xf32>, %ws_conv_col_262144_s413: memref<262144xf32>, %s288: memref<1048576xf32>, %s602: memref<2048xf32>, %s603: memref<2048xf32>, %s289: memref<2048xf32>, %s290: memref<2048xf32>, %ws_conv_col_524288_s416: memref<524288xf32>, %s291: memref<2097152xf32>, %s605: memref<2048xf32>, %s606: memref<2048xf32>, %s292: memref<2048xf32>, %s293: memref<2048xf32>, %ws_conv_col_1048576_s421: memref<1048576xf32>, %s294: memref<1048576xf32>, %s608: memref<512xf32>, %s609: memref<512xf32>, %s295: memref<512xf32>, %s296: memref<512xf32>, %ws_conv_col_2359296_s425: memref<2359296xf32>, %s297: memref<2359296xf32>, %s611: memref<512xf32>, %s612: memref<512xf32>, %s298: memref<512xf32>, %s299: memref<512xf32>, %ws_conv_col_262144_s429: memref<262144xf32>, %s300: memref<1048576xf32>, %s614: memref<2048xf32>, %s615: memref<2048xf32>, %s301: memref<2048xf32>, %s302: memref<2048xf32>, %ws_conv_col_1048576_s434: memref<1048576xf32>, %s303: memref<1048576xf32>, %s617: memref<512xf32>, %s618: memref<512xf32>, %s304: memref<512xf32>, %s305: memref<512xf32>, %ws_conv_col_2359296_s438: memref<2359296xf32>, %s306: memref<2359296xf32>, %s620: memref<512xf32>, %s621: memref<512xf32>, %s307: memref<512xf32>, %s308: memref<512xf32>, %ws_conv_col_262144_s442: memref<262144xf32>, %s309: memref<1048576xf32>, %s623: memref<2048xf32>, %s624: memref<2048xf32>, %s310: memref<2048xf32>, %s311: memref<2048xf32>, %s312: memref<2048000xf32>, %s1150: memref<10000xf32>, %s313: memref<1000xf32>) {
    %c1587000 = arith.constant 1587000 : index
    %c12288 = arith.constant 12288 : index
    %c640 = arith.constant 640 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c8028160 = arith.constant 8028160 : index
    %c2007040 = arith.constant 2007040 : index
    %c2560 = arith.constant 2560 : index
    %c3136 = arith.constant 3136 : index
    %c256 = arith.constant 256 : index
    %c1280 = arith.constant 1280 : index
    %c128 = arith.constant 128 : index
    %c4014080 = arith.constant 4014080 : index
    %c9142272 = arith.constant 9142272 : index
    %c7936 = arith.constant 7936 : index
    %c1152 = arith.constant 1152 : index
    %c1003520 = arith.constant 1003520 : index
    %c5120 = arith.constant 5120 : index
    %c784 = arith.constant 784 : index
    %c512 = arith.constant 512 : index
    %c2031616 = arith.constant 2031616 : index
    %c4718592 = arith.constant 4718592 : index
    %c4096 = arith.constant 4096 : index
    %c501760 = arith.constant 501760 : index
    %c10240 = arith.constant 10240 : index
    %c196 = arith.constant 196 : index
    %c1024 = arith.constant 1024 : index
    %c1048576 = arith.constant 1048576 : index
    %c2048 = arith.constant 2048 : index
    %c2359296 = arith.constant 2359296 : index
    %c250880 = arith.constant 250880 : index
    %c262144 = arith.constant 262144 : index
    %c524288 = arith.constant 524288 : index
    %c10 = arith.constant 10 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_s2d_x_1587000_s0 = memref.alloc() : memref<1587000xf32>
    %ws_conv_s2d_w_12288_s0 = memref.alloc() : memref<12288xf32>
    %s627 = memref.alloc() : memref<8028160xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s630 = memref.alloc() : memref<64xf32>
    %s631 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s629 = memref.alloc() : memref<8028160xf32>
    %s634 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s7 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s7 = memref.alloc() : memref<14336xf32>
    %s637 = memref.alloc() : memref<64xf32>
    %s638 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s639 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s11 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s11 = memref.alloc() : memref<14336xf32>
    %s642 = memref.alloc() : memref<64xf32>
    %s643 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s11 = memref.alloc() : memref<64xf32>
    %s644 = memref.alloc() : memref<8028160xf32>
    %ws_bn_32768_a_s15 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s15 = memref.alloc() : memref<32768xf32>
    %s647 = memref.alloc() : memref<256xf32>
    %s648 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s15 = memref.alloc() : memref<256xf32>
    %s649 = memref.alloc() : memref<8028160xf32>
    %ws_bn_32768_a_s18 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s18 = memref.alloc() : memref<32768xf32>
    %s652 = memref.alloc() : memref<256xf32>
    %s653 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s18 = memref.alloc() : memref<256xf32>
    %s654 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s23 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s23 = memref.alloc() : memref<14336xf32>
    %s657 = memref.alloc() : memref<64xf32>
    %s658 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s23 = memref.alloc() : memref<64xf32>
    %s659 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s27 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s27 = memref.alloc() : memref<14336xf32>
    %s662 = memref.alloc() : memref<64xf32>
    %s663 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s27 = memref.alloc() : memref<64xf32>
    %s664 = memref.alloc() : memref<8028160xf32>
    %ws_bn_32768_a_s31 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s31 = memref.alloc() : memref<32768xf32>
    %s667 = memref.alloc() : memref<256xf32>
    %s668 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s31 = memref.alloc() : memref<256xf32>
    %s669 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s36 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s36 = memref.alloc() : memref<14336xf32>
    %s672 = memref.alloc() : memref<64xf32>
    %s673 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s36 = memref.alloc() : memref<64xf32>
    %s674 = memref.alloc() : memref<2007040xf32>
    %ws_bn_14336_a_s40 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s40 = memref.alloc() : memref<14336xf32>
    %s677 = memref.alloc() : memref<64xf32>
    %s678 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s40 = memref.alloc() : memref<64xf32>
    %s679 = memref.alloc() : memref<8028160xf32>
    %ws_bn_32768_a_s44 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s44 = memref.alloc() : memref<32768xf32>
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
    %ws_conv_part_1015808_s52 = memref.alloc() : memref<1015808xf32>
    %s689 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s53 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s53 = memref.alloc() : memref<20480xf32>
    %s692 = memref.alloc() : memref<128xf32>
    %s693 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s53 = memref.alloc() : memref<128xf32>
    %s694 = memref.alloc() : memref<4014080xf32>
    %ws_bn_81920_a_s57 = memref.alloc() : memref<81920xf32>
    %ws_bn_81920_b_s57 = memref.alloc() : memref<81920xf32>
    %s697 = memref.alloc() : memref<512xf32>
    %s698 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s57 = memref.alloc() : memref<512xf32>
    %ws_conv_part_4063232_s59 = memref.alloc() : memref<4063232xf32>
    %s699 = memref.alloc() : memref<4014080xf32>
    %ws_bn_81920_a_s60 = memref.alloc() : memref<81920xf32>
    %ws_bn_81920_b_s60 = memref.alloc() : memref<81920xf32>
    %s702 = memref.alloc() : memref<512xf32>
    %s703 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s60 = memref.alloc() : memref<512xf32>
    %s704 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s65 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s65 = memref.alloc() : memref<20480xf32>
    %s707 = memref.alloc() : memref<128xf32>
    %s708 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s65 = memref.alloc() : memref<128xf32>
    %s709 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s69 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s69 = memref.alloc() : memref<20480xf32>
    %s712 = memref.alloc() : memref<128xf32>
    %s713 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s69 = memref.alloc() : memref<128xf32>
    %s714 = memref.alloc() : memref<4014080xf32>
    %ws_bn_16384_a_s73 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s73 = memref.alloc() : memref<16384xf32>
    %s717 = memref.alloc() : memref<512xf32>
    %s718 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s73 = memref.alloc() : memref<512xf32>
    %s719 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s78 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s78 = memref.alloc() : memref<20480xf32>
    %s722 = memref.alloc() : memref<128xf32>
    %s723 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s78 = memref.alloc() : memref<128xf32>
    %s724 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s82 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s82 = memref.alloc() : memref<20480xf32>
    %s727 = memref.alloc() : memref<128xf32>
    %s728 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s82 = memref.alloc() : memref<128xf32>
    %s729 = memref.alloc() : memref<4014080xf32>
    %ws_bn_81920_a_s86 = memref.alloc() : memref<81920xf32>
    %ws_bn_81920_b_s86 = memref.alloc() : memref<81920xf32>
    %s732 = memref.alloc() : memref<512xf32>
    %s733 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s86 = memref.alloc() : memref<512xf32>
    %s734 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s91 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s91 = memref.alloc() : memref<20480xf32>
    %s737 = memref.alloc() : memref<128xf32>
    %s738 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s91 = memref.alloc() : memref<128xf32>
    %s739 = memref.alloc() : memref<1003520xf32>
    %ws_bn_20480_a_s95 = memref.alloc() : memref<20480xf32>
    %ws_bn_20480_b_s95 = memref.alloc() : memref<20480xf32>
    %s742 = memref.alloc() : memref<128xf32>
    %s743 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s95 = memref.alloc() : memref<128xf32>
    %s744 = memref.alloc() : memref<4014080xf32>
    %ws_bn_81920_a_s99 = memref.alloc() : memref<81920xf32>
    %ws_bn_81920_b_s99 = memref.alloc() : memref<81920xf32>
    %s747 = memref.alloc() : memref<512xf32>
    %s748 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s99 = memref.alloc() : memref<512xf32>
    %s749 = memref.alloc() : memref<2007040xf32>
    %ws_bn_40960_a_s104 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s104 = memref.alloc() : memref<40960xf32>
    %s752 = memref.alloc() : memref<256xf32>
    %s753 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s104 = memref.alloc() : memref<256xf32>
    %s751 = memref.alloc() : memref<2007040xf32>
    %ws_conv_part_1048576_s107 = memref.alloc() : memref<1048576xf32>
    %s754 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s108 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s108 = memref.alloc() : memref<14336xf32>
    %s757 = memref.alloc() : memref<256xf32>
    %s758 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s108 = memref.alloc() : memref<256xf32>
    %s759 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s112 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s112 = memref.alloc() : memref<57344xf32>
    %s762 = memref.alloc() : memref<1024xf32>
    %s763 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s112 = memref.alloc() : memref<1024xf32>
    %ws_conv_part_2097152_s114 = memref.alloc() : memref<2097152xf32>
    %s764 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s115 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s115 = memref.alloc() : memref<57344xf32>
    %s767 = memref.alloc() : memref<1024xf32>
    %s768 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s115 = memref.alloc() : memref<1024xf32>
    %s769 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s120 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s120 = memref.alloc() : memref<14336xf32>
    %s772 = memref.alloc() : memref<256xf32>
    %s773 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s120 = memref.alloc() : memref<256xf32>
    %s771 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s123 = memref.alloc() : memref<1048576xf32>
    %s774 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s124 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s124 = memref.alloc() : memref<14336xf32>
    %s777 = memref.alloc() : memref<256xf32>
    %s778 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s124 = memref.alloc() : memref<256xf32>
    %s779 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s128 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s128 = memref.alloc() : memref<57344xf32>
    %s782 = memref.alloc() : memref<1024xf32>
    %s783 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s128 = memref.alloc() : memref<1024xf32>
    %s784 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s133 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s133 = memref.alloc() : memref<14336xf32>
    %s787 = memref.alloc() : memref<256xf32>
    %s788 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s133 = memref.alloc() : memref<256xf32>
    %s786 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s136 = memref.alloc() : memref<1048576xf32>
    %s789 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s137 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s137 = memref.alloc() : memref<14336xf32>
    %s792 = memref.alloc() : memref<256xf32>
    %s793 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s137 = memref.alloc() : memref<256xf32>
    %s794 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s141 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s141 = memref.alloc() : memref<57344xf32>
    %s797 = memref.alloc() : memref<1024xf32>
    %s798 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s141 = memref.alloc() : memref<1024xf32>
    %s799 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s146 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s146 = memref.alloc() : memref<14336xf32>
    %s802 = memref.alloc() : memref<256xf32>
    %s803 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s146 = memref.alloc() : memref<256xf32>
    %s801 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s149 = memref.alloc() : memref<1048576xf32>
    %s804 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s150 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s150 = memref.alloc() : memref<14336xf32>
    %s807 = memref.alloc() : memref<256xf32>
    %s808 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s150 = memref.alloc() : memref<256xf32>
    %s809 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s154 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s154 = memref.alloc() : memref<57344xf32>
    %s812 = memref.alloc() : memref<1024xf32>
    %s813 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s154 = memref.alloc() : memref<1024xf32>
    %s814 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s159 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s159 = memref.alloc() : memref<14336xf32>
    %s817 = memref.alloc() : memref<256xf32>
    %s818 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s159 = memref.alloc() : memref<256xf32>
    %s816 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s162 = memref.alloc() : memref<1048576xf32>
    %s819 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s163 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s163 = memref.alloc() : memref<14336xf32>
    %s822 = memref.alloc() : memref<256xf32>
    %s823 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s163 = memref.alloc() : memref<256xf32>
    %s824 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s167 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s167 = memref.alloc() : memref<57344xf32>
    %s827 = memref.alloc() : memref<1024xf32>
    %s828 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s167 = memref.alloc() : memref<1024xf32>
    %s829 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s172 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s172 = memref.alloc() : memref<14336xf32>
    %s832 = memref.alloc() : memref<256xf32>
    %s833 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s172 = memref.alloc() : memref<256xf32>
    %s831 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s175 = memref.alloc() : memref<1048576xf32>
    %s834 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s176 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s176 = memref.alloc() : memref<14336xf32>
    %s837 = memref.alloc() : memref<256xf32>
    %s838 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s176 = memref.alloc() : memref<256xf32>
    %s839 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s180 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s180 = memref.alloc() : memref<57344xf32>
    %s842 = memref.alloc() : memref<1024xf32>
    %s843 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s180 = memref.alloc() : memref<1024xf32>
    %s844 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s185 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s185 = memref.alloc() : memref<14336xf32>
    %s847 = memref.alloc() : memref<256xf32>
    %s848 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s185 = memref.alloc() : memref<256xf32>
    %s846 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s188 = memref.alloc() : memref<1048576xf32>
    %s849 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s189 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s189 = memref.alloc() : memref<14336xf32>
    %s852 = memref.alloc() : memref<256xf32>
    %s853 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s189 = memref.alloc() : memref<256xf32>
    %s854 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s193 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s193 = memref.alloc() : memref<57344xf32>
    %s857 = memref.alloc() : memref<1024xf32>
    %s858 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s193 = memref.alloc() : memref<1024xf32>
    %s859 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s198 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s198 = memref.alloc() : memref<14336xf32>
    %s862 = memref.alloc() : memref<256xf32>
    %s863 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s198 = memref.alloc() : memref<256xf32>
    %s861 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s201 = memref.alloc() : memref<1048576xf32>
    %s864 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s202 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s202 = memref.alloc() : memref<14336xf32>
    %s867 = memref.alloc() : memref<256xf32>
    %s868 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s202 = memref.alloc() : memref<256xf32>
    %s869 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s206 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s206 = memref.alloc() : memref<57344xf32>
    %s872 = memref.alloc() : memref<1024xf32>
    %s873 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s206 = memref.alloc() : memref<1024xf32>
    %s874 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s211 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s211 = memref.alloc() : memref<14336xf32>
    %s877 = memref.alloc() : memref<256xf32>
    %s878 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s211 = memref.alloc() : memref<256xf32>
    %s876 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s214 = memref.alloc() : memref<1048576xf32>
    %s879 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s215 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s215 = memref.alloc() : memref<14336xf32>
    %s882 = memref.alloc() : memref<256xf32>
    %s883 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s215 = memref.alloc() : memref<256xf32>
    %s884 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s219 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s219 = memref.alloc() : memref<57344xf32>
    %s887 = memref.alloc() : memref<1024xf32>
    %s888 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s219 = memref.alloc() : memref<1024xf32>
    %s889 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s224 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s224 = memref.alloc() : memref<14336xf32>
    %s892 = memref.alloc() : memref<256xf32>
    %s893 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s224 = memref.alloc() : memref<256xf32>
    %s891 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s227 = memref.alloc() : memref<1048576xf32>
    %s894 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s228 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s228 = memref.alloc() : memref<14336xf32>
    %s897 = memref.alloc() : memref<256xf32>
    %s898 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s228 = memref.alloc() : memref<256xf32>
    %s899 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s232 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s232 = memref.alloc() : memref<57344xf32>
    %s902 = memref.alloc() : memref<1024xf32>
    %s903 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s232 = memref.alloc() : memref<1024xf32>
    %s904 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s237 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s237 = memref.alloc() : memref<14336xf32>
    %s907 = memref.alloc() : memref<256xf32>
    %s908 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s237 = memref.alloc() : memref<256xf32>
    %s906 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s240 = memref.alloc() : memref<1048576xf32>
    %s909 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s241 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s241 = memref.alloc() : memref<14336xf32>
    %s912 = memref.alloc() : memref<256xf32>
    %s913 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s241 = memref.alloc() : memref<256xf32>
    %s914 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s245 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s245 = memref.alloc() : memref<57344xf32>
    %s917 = memref.alloc() : memref<1024xf32>
    %s918 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s245 = memref.alloc() : memref<1024xf32>
    %s919 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s250 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s250 = memref.alloc() : memref<14336xf32>
    %s922 = memref.alloc() : memref<256xf32>
    %s923 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s250 = memref.alloc() : memref<256xf32>
    %s921 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s253 = memref.alloc() : memref<1048576xf32>
    %s924 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s254 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s254 = memref.alloc() : memref<14336xf32>
    %s927 = memref.alloc() : memref<256xf32>
    %s928 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s254 = memref.alloc() : memref<256xf32>
    %s929 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s258 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s258 = memref.alloc() : memref<57344xf32>
    %s932 = memref.alloc() : memref<1024xf32>
    %s933 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s258 = memref.alloc() : memref<1024xf32>
    %s934 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s263 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s263 = memref.alloc() : memref<14336xf32>
    %s937 = memref.alloc() : memref<256xf32>
    %s938 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s263 = memref.alloc() : memref<256xf32>
    %s936 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s266 = memref.alloc() : memref<1048576xf32>
    %s939 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s267 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s267 = memref.alloc() : memref<14336xf32>
    %s942 = memref.alloc() : memref<256xf32>
    %s943 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s267 = memref.alloc() : memref<256xf32>
    %s944 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s271 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s271 = memref.alloc() : memref<57344xf32>
    %s947 = memref.alloc() : memref<1024xf32>
    %s948 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s271 = memref.alloc() : memref<1024xf32>
    %s949 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s276 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s276 = memref.alloc() : memref<14336xf32>
    %s952 = memref.alloc() : memref<256xf32>
    %s953 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s276 = memref.alloc() : memref<256xf32>
    %s951 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s279 = memref.alloc() : memref<1048576xf32>
    %s954 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s280 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s280 = memref.alloc() : memref<14336xf32>
    %s957 = memref.alloc() : memref<256xf32>
    %s958 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s280 = memref.alloc() : memref<256xf32>
    %s959 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s284 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s284 = memref.alloc() : memref<57344xf32>
    %s962 = memref.alloc() : memref<1024xf32>
    %s963 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s284 = memref.alloc() : memref<1024xf32>
    %s964 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s289 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s289 = memref.alloc() : memref<14336xf32>
    %s967 = memref.alloc() : memref<256xf32>
    %s968 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s289 = memref.alloc() : memref<256xf32>
    %s966 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s292 = memref.alloc() : memref<1048576xf32>
    %s969 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s293 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s293 = memref.alloc() : memref<14336xf32>
    %s972 = memref.alloc() : memref<256xf32>
    %s973 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s293 = memref.alloc() : memref<256xf32>
    %s974 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s297 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s297 = memref.alloc() : memref<57344xf32>
    %s977 = memref.alloc() : memref<1024xf32>
    %s978 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s297 = memref.alloc() : memref<1024xf32>
    %s979 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s302 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s302 = memref.alloc() : memref<14336xf32>
    %s982 = memref.alloc() : memref<256xf32>
    %s983 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s302 = memref.alloc() : memref<256xf32>
    %s981 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s305 = memref.alloc() : memref<1048576xf32>
    %s984 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s306 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s306 = memref.alloc() : memref<14336xf32>
    %s987 = memref.alloc() : memref<256xf32>
    %s988 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s306 = memref.alloc() : memref<256xf32>
    %s989 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s310 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s310 = memref.alloc() : memref<57344xf32>
    %s992 = memref.alloc() : memref<1024xf32>
    %s993 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s310 = memref.alloc() : memref<1024xf32>
    %s994 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s315 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s315 = memref.alloc() : memref<14336xf32>
    %s997 = memref.alloc() : memref<256xf32>
    %s998 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s315 = memref.alloc() : memref<256xf32>
    %s996 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s318 = memref.alloc() : memref<1048576xf32>
    %s999 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s319 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s319 = memref.alloc() : memref<14336xf32>
    %s1002 = memref.alloc() : memref<256xf32>
    %s1003 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s319 = memref.alloc() : memref<256xf32>
    %s1004 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s323 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s323 = memref.alloc() : memref<57344xf32>
    %s1007 = memref.alloc() : memref<1024xf32>
    %s1008 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s323 = memref.alloc() : memref<1024xf32>
    %s1009 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s328 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s328 = memref.alloc() : memref<14336xf32>
    %s1012 = memref.alloc() : memref<256xf32>
    %s1013 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s328 = memref.alloc() : memref<256xf32>
    %s1011 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s331 = memref.alloc() : memref<1048576xf32>
    %s1014 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s332 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s332 = memref.alloc() : memref<14336xf32>
    %s1017 = memref.alloc() : memref<256xf32>
    %s1018 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s332 = memref.alloc() : memref<256xf32>
    %s1019 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s336 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s336 = memref.alloc() : memref<57344xf32>
    %s1022 = memref.alloc() : memref<1024xf32>
    %s1023 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s336 = memref.alloc() : memref<1024xf32>
    %s1024 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s341 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s341 = memref.alloc() : memref<14336xf32>
    %s1027 = memref.alloc() : memref<256xf32>
    %s1028 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s341 = memref.alloc() : memref<256xf32>
    %s1026 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s344 = memref.alloc() : memref<1048576xf32>
    %s1029 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s345 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s345 = memref.alloc() : memref<14336xf32>
    %s1032 = memref.alloc() : memref<256xf32>
    %s1033 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s345 = memref.alloc() : memref<256xf32>
    %s1034 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s349 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s349 = memref.alloc() : memref<57344xf32>
    %s1037 = memref.alloc() : memref<1024xf32>
    %s1038 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s349 = memref.alloc() : memref<1024xf32>
    %s1039 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s354 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s354 = memref.alloc() : memref<14336xf32>
    %s1042 = memref.alloc() : memref<256xf32>
    %s1043 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s354 = memref.alloc() : memref<256xf32>
    %s1041 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s357 = memref.alloc() : memref<1048576xf32>
    %s1044 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s358 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s358 = memref.alloc() : memref<14336xf32>
    %s1047 = memref.alloc() : memref<256xf32>
    %s1048 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s358 = memref.alloc() : memref<256xf32>
    %s1049 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s362 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s362 = memref.alloc() : memref<57344xf32>
    %s1052 = memref.alloc() : memref<1024xf32>
    %s1053 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s362 = memref.alloc() : memref<1024xf32>
    %s1054 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s367 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s367 = memref.alloc() : memref<14336xf32>
    %s1057 = memref.alloc() : memref<256xf32>
    %s1058 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s367 = memref.alloc() : memref<256xf32>
    %s1056 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s370 = memref.alloc() : memref<1048576xf32>
    %s1059 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s371 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s371 = memref.alloc() : memref<14336xf32>
    %s1062 = memref.alloc() : memref<256xf32>
    %s1063 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s371 = memref.alloc() : memref<256xf32>
    %s1064 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s375 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s375 = memref.alloc() : memref<57344xf32>
    %s1067 = memref.alloc() : memref<1024xf32>
    %s1068 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s375 = memref.alloc() : memref<1024xf32>
    %s1069 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s380 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s380 = memref.alloc() : memref<14336xf32>
    %s1072 = memref.alloc() : memref<256xf32>
    %s1073 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s380 = memref.alloc() : memref<256xf32>
    %s1071 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s383 = memref.alloc() : memref<1048576xf32>
    %s1074 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s384 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s384 = memref.alloc() : memref<14336xf32>
    %s1077 = memref.alloc() : memref<256xf32>
    %s1078 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s384 = memref.alloc() : memref<256xf32>
    %s1079 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s388 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s388 = memref.alloc() : memref<57344xf32>
    %s1082 = memref.alloc() : memref<1024xf32>
    %s1083 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s388 = memref.alloc() : memref<1024xf32>
    %s1084 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s393 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s393 = memref.alloc() : memref<14336xf32>
    %s1087 = memref.alloc() : memref<256xf32>
    %s1088 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s393 = memref.alloc() : memref<256xf32>
    %s1086 = memref.alloc() : memref<501760xf32>
    %ws_conv_part_1048576_s396 = memref.alloc() : memref<1048576xf32>
    %s1089 = memref.alloc() : memref<501760xf32>
    %ws_bn_14336_a_s397 = memref.alloc() : memref<14336xf32>
    %ws_bn_14336_b_s397 = memref.alloc() : memref<14336xf32>
    %s1092 = memref.alloc() : memref<256xf32>
    %s1093 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s397 = memref.alloc() : memref<256xf32>
    %s1094 = memref.alloc() : memref<2007040xf32>
    %ws_bn_57344_a_s401 = memref.alloc() : memref<57344xf32>
    %ws_bn_57344_b_s401 = memref.alloc() : memref<57344xf32>
    %s1097 = memref.alloc() : memref<1024xf32>
    %s1098 = memref.alloc() : memref<1024xf32>
    %ws_bn_1024_var_s401 = memref.alloc() : memref<1024xf32>
    %s1099 = memref.alloc() : memref<1003520xf32>
    %ws_bn_28672_a_s406 = memref.alloc() : memref<28672xf32>
    %ws_bn_28672_b_s406 = memref.alloc() : memref<28672xf32>
    %s1102 = memref.alloc() : memref<512xf32>
    %s1103 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s406 = memref.alloc() : memref<512xf32>
    %s1101 = memref.alloc() : memref<1003520xf32>
    %ws_conv_part_1048576_s409 = memref.alloc() : memref<1048576xf32>
    %s1104 = memref.alloc() : memref<250880xf32>
    %ws_bn_17920_a_s410 = memref.alloc() : memref<17920xf32>
    %ws_bn_17920_b_s410 = memref.alloc() : memref<17920xf32>
    %s1107 = memref.alloc() : memref<512xf32>
    %s1108 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s410 = memref.alloc() : memref<512xf32>
    %s1106 = memref.alloc() : memref<250880xf32>
    %ws_conv_part_1048576_s413 = memref.alloc() : memref<1048576xf32>
    %s1109 = memref.alloc() : memref<1003520xf32>
    %ws_bn_71680_a_s414 = memref.alloc() : memref<71680xf32>
    %ws_bn_71680_b_s414 = memref.alloc() : memref<71680xf32>
    %s1112 = memref.alloc() : memref<2048xf32>
    %s1113 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s414 = memref.alloc() : memref<2048xf32>
    %s1111 = memref.alloc() : memref<1003520xf32>
    %ws_conv_part_1048576_s416 = memref.alloc() : memref<1048576xf32>
    %s1114 = memref.alloc() : memref<1003520xf32>
    %ws_bn_71680_a_s417 = memref.alloc() : memref<71680xf32>
    %ws_bn_71680_b_s417 = memref.alloc() : memref<71680xf32>
    %s1117 = memref.alloc() : memref<2048xf32>
    %s1118 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s417 = memref.alloc() : memref<2048xf32>
    %ws_conv_part_1048576_s421 = memref.alloc() : memref<1048576xf32>
    %s1119 = memref.alloc() : memref<250880xf32>
    %ws_bn_17920_a_s422 = memref.alloc() : memref<17920xf32>
    %ws_bn_17920_b_s422 = memref.alloc() : memref<17920xf32>
    %s1122 = memref.alloc() : memref<512xf32>
    %s1123 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s422 = memref.alloc() : memref<512xf32>
    %s1121 = memref.alloc() : memref<250880xf32>
    %ws_conv_part_1048576_s425 = memref.alloc() : memref<1048576xf32>
    %s1124 = memref.alloc() : memref<250880xf32>
    %ws_bn_17920_a_s426 = memref.alloc() : memref<17920xf32>
    %ws_bn_17920_b_s426 = memref.alloc() : memref<17920xf32>
    %s1127 = memref.alloc() : memref<512xf32>
    %s1128 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s426 = memref.alloc() : memref<512xf32>
    %s1126 = memref.alloc() : memref<250880xf32>
    %ws_conv_part_1048576_s429 = memref.alloc() : memref<1048576xf32>
    %s1129 = memref.alloc() : memref<1003520xf32>
    %ws_bn_71680_a_s430 = memref.alloc() : memref<71680xf32>
    %ws_bn_71680_b_s430 = memref.alloc() : memref<71680xf32>
    %s1132 = memref.alloc() : memref<2048xf32>
    %s1133 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s430 = memref.alloc() : memref<2048xf32>
    %s1131 = memref.alloc() : memref<1003520xf32>
    %ws_conv_part_1048576_s434 = memref.alloc() : memref<1048576xf32>
    %s1134 = memref.alloc() : memref<250880xf32>
    %ws_bn_17920_a_s435 = memref.alloc() : memref<17920xf32>
    %ws_bn_17920_b_s435 = memref.alloc() : memref<17920xf32>
    %s1137 = memref.alloc() : memref<512xf32>
    %s1138 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s435 = memref.alloc() : memref<512xf32>
    %s1136 = memref.alloc() : memref<250880xf32>
    %ws_conv_part_1048576_s438 = memref.alloc() : memref<1048576xf32>
    %s1139 = memref.alloc() : memref<250880xf32>
    %ws_bn_17920_a_s439 = memref.alloc() : memref<17920xf32>
    %ws_bn_17920_b_s439 = memref.alloc() : memref<17920xf32>
    %s1142 = memref.alloc() : memref<512xf32>
    %s1143 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s439 = memref.alloc() : memref<512xf32>
    %s1141 = memref.alloc() : memref<250880xf32>
    %ws_conv_part_1048576_s442 = memref.alloc() : memref<1048576xf32>
    %s1144 = memref.alloc() : memref<1003520xf32>
    %ws_bn_71680_a_s443 = memref.alloc() : memref<71680xf32>
    %ws_bn_71680_b_s443 = memref.alloc() : memref<71680xf32>
    %s1147 = memref.alloc() : memref<2048xf32>
    %s1148 = memref.alloc() : memref<2048xf32>
    %ws_bn_2048_var_s443 = memref.alloc() : memref<2048xf32>
    %s1146 = memref.alloc() : memref<1003520xf32>
    %s1149 = memref.alloc() : memref<20480xf32>
    func.call @conv_s2d_input(%s626, %ws_conv_s2d_x_1587000_s0, %c1587000) {kcert.stage = "s0_archived_conv_s2d_0"} : (memref<1505280xf32>, memref<1587000xf32>, index) -> ()
    func.call @conv_s2d_weight(%s0, %ws_conv_s2d_w_12288_s0, %c12288) {kcert.stage = "s0_archived_conv_s2d_1"} : (memref<9408xf32>, memref<12288xf32>, index) -> ()
    func.call @conv2d(%ws_conv_s2d_x_1587000_s0, %ws_conv_s2d_w_12288_s0, %s627, %c640) {kcert.stage = "s0_archived_conv_s2d_2"} : (memref<1587000xf32>, memref<12288xf32>, memref<8028160xf32>, index) -> ()
    func.call @tensor_op(%s316, %s319, %s322, %s325, %s328, %s331, %s334, %s337, %s340, %s343, %s346, %s349, %s352, %s355, %s358, %s361, %s364, %s367, %s370, %s373, %s376, %s379, %s382, %s385, %s388, %s391, %s394, %s397, %s400, %s403, %s406, %s409, %s412, %s415, %s418, %s421, %s424, %s427, %s430, %s433, %s436, %s439, %s442, %s445, %s448, %s451, %s454, %s457, %s460, %s463, %s466, %s469, %s472, %s475, %s478, %s481, %s484, %s487, %s490, %s493, %s496, %s499, %s502, %s505, %s508, %s511, %s514, %s517, %s520, %s523, %s526, %s529, %s532, %s535, %s538, %s541, %s544, %s547, %s550, %s553, %s556, %s559, %s562, %s565, %s568, %s571, %s574, %s577, %s580, %s583, %s586, %s589, %s592, %s595, %s598, %s601, %s604, %s607, %s610, %s613, %s616, %s619, %s622, %s625, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s627, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<8028160xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s627, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s630, %s631, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<8028160xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s314, %s315, %s630, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s627, %s630, %s631, %s1, %s2, %s629, %c8028160) {kcert.stage = "s3_archived_bn_apply"} : (memref<8028160xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<8028160xf32>, index) -> ()
    func.call @pool(%s629, %s632, %c640) {kcert.stage = "s5_archived_pool"} : (memref<8028160xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_0(%s632, %s3, %s634, %c640) {kcert.stage = "s6_archived_conv_tf32"} : (memref<2007040xf32>, memref<4096xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s634, %ws_bn_14336_a_s7, %ws_bn_14336_b_s7, %c64) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s634, %ws_bn_14336_a_s7, %ws_bn_14336_b_s7, %s637, %s638, %ws_bn_64_var_s7, %s317, %s318, %c64) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s634, %s637, %s638, %s4, %s5, %s636, %c2007040) {kcert.stage = "s8_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_1(%s636, %s6, %s639, %c640) {kcert.stage = "s10_archived_conv_tf32"} : (memref<2007040xf32>, memref<36864xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s639, %ws_bn_14336_a_s11, %ws_bn_14336_b_s11, %c64) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s639, %ws_bn_14336_a_s11, %ws_bn_14336_b_s11, %s642, %s643, %ws_bn_64_var_s11, %s320, %s321, %c64) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s639, %s642, %s643, %s7, %s8, %s641, %c2007040) {kcert.stage = "s12_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s9, %s641, %s644, %c2560, %c3136, %c64) {kcert.stage = "s14_archived_conv_1x1_tf32"} : (memref<16384xf32>, memref<2007040xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s644, %ws_bn_32768_a_s15, %ws_bn_32768_b_s15, %c256) {kcert.stage = "s15_archived_bn_stats_0"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s644, %ws_bn_32768_a_s15, %ws_bn_32768_b_s15, %s647, %s648, %ws_bn_256_var_s15, %s323, %s324, %c256) {kcert.stage = "s15_archived_bn_stats_1"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_1(%s644, %s647, %s648, %s10, %s11, %s646, %c8028160) {kcert.stage = "s16_archived_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s12, %s632, %s649, %c2560, %c3136, %c64) {kcert.stage = "s17_archived_conv_1x1_tf32"} : (memref<16384xf32>, memref<2007040xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s649, %ws_bn_32768_a_s18, %ws_bn_32768_b_s18, %c256) {kcert.stage = "s18_archived_bn_stats_0"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s649, %ws_bn_32768_a_s18, %ws_bn_32768_b_s18, %s652, %s653, %ws_bn_256_var_s18, %s326, %s327, %c256) {kcert.stage = "s18_archived_bn_stats_1"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_2(%s649, %s652, %s653, %s13, %s14, %s646, %c8028160) {kcert.stage = "s19_archived_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv2d_2(%s646, %s15, %s654, %c640) {kcert.stage = "s22_archived_conv_tf32"} : (memref<8028160xf32>, memref<16384xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s654, %ws_bn_14336_a_s23, %ws_bn_14336_b_s23, %c64) {kcert.stage = "s23_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s654, %ws_bn_14336_a_s23, %ws_bn_14336_b_s23, %s657, %s658, %ws_bn_64_var_s23, %s329, %s330, %c64) {kcert.stage = "s23_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s654, %s657, %s658, %s16, %s17, %s656, %c2007040) {kcert.stage = "s24_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_1(%s656, %s18, %s659, %c640) {kcert.stage = "s26_archived_conv_tf32"} : (memref<2007040xf32>, memref<36864xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s659, %ws_bn_14336_a_s27, %ws_bn_14336_b_s27, %c64) {kcert.stage = "s27_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s659, %ws_bn_14336_a_s27, %ws_bn_14336_b_s27, %s662, %s663, %ws_bn_64_var_s27, %s332, %s333, %c64) {kcert.stage = "s27_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s659, %s662, %s663, %s19, %s20, %s661, %c2007040) {kcert.stage = "s28_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s21, %s661, %s664, %c2560, %c3136, %c64) {kcert.stage = "s30_archived_conv_1x1_tf32"} : (memref<16384xf32>, memref<2007040xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s664, %ws_bn_32768_a_s31, %ws_bn_32768_b_s31, %c256) {kcert.stage = "s31_archived_bn_stats_0"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s664, %ws_bn_32768_a_s31, %ws_bn_32768_b_s31, %s667, %s668, %ws_bn_256_var_s31, %s335, %s336, %c256) {kcert.stage = "s31_archived_bn_stats_1"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_3(%s664, %s667, %s668, %s22, %s23, %s646, %s666, %c8028160) {kcert.stage = "s32_archived_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv2d_2(%s666, %s24, %s669, %c640) {kcert.stage = "s35_archived_conv_tf32"} : (memref<8028160xf32>, memref<16384xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s669, %ws_bn_14336_a_s36, %ws_bn_14336_b_s36, %c64) {kcert.stage = "s36_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s669, %ws_bn_14336_a_s36, %ws_bn_14336_b_s36, %s672, %s673, %ws_bn_64_var_s36, %s338, %s339, %c64) {kcert.stage = "s36_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s669, %s672, %s673, %s25, %s26, %s671, %c2007040) {kcert.stage = "s37_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv2d_1(%s671, %s27, %s674, %c640) {kcert.stage = "s39_archived_conv_tf32"} : (memref<2007040xf32>, memref<36864xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s674, %ws_bn_14336_a_s40, %ws_bn_14336_b_s40, %c64) {kcert.stage = "s40_archived_bn_stats_0"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s674, %ws_bn_14336_a_s40, %ws_bn_14336_b_s40, %s677, %s678, %ws_bn_64_var_s40, %s341, %s342, %c64) {kcert.stage = "s40_archived_bn_stats_1"} : (memref<2007040xf32>, memref<14336xf32>, memref<14336xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s674, %s677, %s678, %s28, %s29, %s676, %c2007040) {kcert.stage = "s41_archived_bn_apply"} : (memref<2007040xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s30, %s676, %s679, %c2560, %c3136, %c64) {kcert.stage = "s43_archived_conv_1x1_tf32"} : (memref<16384xf32>, memref<2007040xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s679, %ws_bn_32768_a_s44, %ws_bn_32768_b_s44, %c256) {kcert.stage = "s44_archived_bn_stats_0"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s679, %ws_bn_32768_a_s44, %ws_bn_32768_b_s44, %s682, %s683, %ws_bn_256_var_s44, %s344, %s345, %c256) {kcert.stage = "s44_archived_bn_stats_1"} : (memref<8028160xf32>, memref<32768xf32>, memref<32768xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_3(%s679, %s682, %s683, %s31, %s32, %s666, %s681, %c8028160) {kcert.stage = "s45_archived_bn_apply"} : (memref<8028160xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<8028160xf32>, memref<8028160xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_0(%s33, %s681, %s684, %c1280, %c3136, %c256) {kcert.stage = "s48_archived_conv_1x1_tf32"} : (memref<32768xf32>, memref<8028160xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_2(%s684, %ws_bn_28672_a_s49, %ws_bn_28672_b_s49, %c128) {kcert.stage = "s49_archived_bn_stats_0"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s684, %ws_bn_28672_a_s49, %ws_bn_28672_b_s49, %s687, %s688, %ws_bn_128_var_s49, %s347, %s348, %c128) {kcert.stage = "s49_archived_bn_stats_1"} : (memref<4014080xf32>, memref<28672xf32>, memref<28672xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_4(%s684, %s687, %s688, %s34, %s35, %s686, %c4014080) {kcert.stage = "s50_archived_bn_apply"} : (memref<4014080xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_im2col(%s686, %ws_conv_col_9142272_s52, %c9142272) {kcert.stage = "s52_archived_conv_gemm_0"} : (memref<4014080xf32>, memref<9142272xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_9142272_s52, %s36, %ws_conv_part_1015808_s52, %c7936, %c128, %c1152) {kcert.stage = "s52_archived_conv_gemm_1"} : (memref<9142272xf32>, memref<147456xf32>, memref<1015808xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_1015808_s52, %s689, %c1003520) {kcert.stage = "s52_archived_conv_gemm_2"} : (memref<1015808xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s689, %ws_bn_20480_a_s53, %ws_bn_20480_b_s53, %c128) {kcert.stage = "s53_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s689, %ws_bn_20480_a_s53, %ws_bn_20480_b_s53, %s692, %s693, %ws_bn_128_var_s53, %s350, %s351, %c128) {kcert.stage = "s53_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s689, %s692, %s693, %s37, %s38, %s691, %c1003520) {kcert.stage = "s54_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s39, %s691, %s694, %c5120, %c784, %c128) {kcert.stage = "s56_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<1003520xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s694, %ws_bn_81920_a_s57, %ws_bn_81920_b_s57, %c512) {kcert.stage = "s57_archived_bn_stats_0"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s694, %ws_bn_81920_a_s57, %ws_bn_81920_b_s57, %s697, %s698, %ws_bn_512_var_s57, %c512) {kcert.stage = "s57_archived_bn_stats_1"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_0(%s353, %s354, %s697, %ws_bn_512_var_s57, %c512) {kcert.stage = "s57_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_6(%s694, %s697, %s698, %s40, %s41, %s696, %c4014080) {kcert.stage = "s58_archived_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv_im2col_0(%s681, %ws_conv_col_2031616_s59, %c2031616) {kcert.stage = "s59_archived_conv_gemm_0"} : (memref<8028160xf32>, memref<2031616xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_2031616_s59, %s42, %ws_conv_part_4063232_s59, %c7936, %c512, %c256) {kcert.stage = "s59_archived_conv_gemm_1"} : (memref<2031616xf32>, memref<131072xf32>, memref<4063232xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_4063232_s59, %s699, %c4014080) {kcert.stage = "s59_archived_conv_gemm_2"} : (memref<4063232xf32>, memref<4014080xf32>, index) -> ()
    func.call @bn_partials_shifted_4(%s699, %ws_bn_81920_a_s60, %ws_bn_81920_b_s60, %c512) {kcert.stage = "s60_archived_bn_stats_0"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s699, %ws_bn_81920_a_s60, %ws_bn_81920_b_s60, %s702, %s703, %ws_bn_512_var_s60, %c512) {kcert.stage = "s60_archived_bn_stats_1"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_0(%s356, %s357, %s702, %ws_bn_512_var_s60, %c512) {kcert.stage = "s60_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_7(%s699, %s702, %s703, %s43, %s44, %s696, %c4014080) {kcert.stage = "s61_archived_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s45, %s696, %s704, %c1280, %c784, %c512) {kcert.stage = "s64_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<4014080xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s704, %ws_bn_20480_a_s65, %ws_bn_20480_b_s65, %c128) {kcert.stage = "s65_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s704, %ws_bn_20480_a_s65, %ws_bn_20480_b_s65, %s707, %s708, %ws_bn_128_var_s65, %s359, %s360, %c128) {kcert.stage = "s65_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s704, %s707, %s708, %s46, %s47, %s706, %c1003520) {kcert.stage = "s66_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_3(%s706, %s48, %s709, %c1280) {kcert.stage = "s68_archived_conv_tf32"} : (memref<1003520xf32>, memref<147456xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s709, %ws_bn_20480_a_s69, %ws_bn_20480_b_s69, %c128) {kcert.stage = "s69_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s709, %ws_bn_20480_a_s69, %ws_bn_20480_b_s69, %s712, %s713, %ws_bn_128_var_s69, %s362, %s363, %c128) {kcert.stage = "s69_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s709, %s712, %s713, %s49, %s50, %s711, %c1003520) {kcert.stage = "s70_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s51, %s711, %s714, %c5120, %c784, %c128) {kcert.stage = "s72_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<1003520xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_5(%s714, %ws_bn_16384_a_s73, %ws_bn_16384_b_s73, %c512) {kcert.stage = "s73_archived_bn_stats_0"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted_5(%s714, %ws_bn_16384_a_s73, %ws_bn_16384_b_s73, %s717, %s718, %ws_bn_512_var_s73, %c512) {kcert.stage = "s73_archived_bn_stats_1"} : (memref<4014080xf32>, memref<16384xf32>, memref<16384xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_0(%s365, %s366, %s717, %ws_bn_512_var_s73, %c512) {kcert.stage = "s73_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_8(%s714, %s717, %s718, %s52, %s53, %s696, %s716, %c4014080) {kcert.stage = "s74_archived_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s54, %s716, %s719, %c1280, %c784, %c512) {kcert.stage = "s77_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<4014080xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s719, %ws_bn_20480_a_s78, %ws_bn_20480_b_s78, %c128) {kcert.stage = "s78_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s719, %ws_bn_20480_a_s78, %ws_bn_20480_b_s78, %s722, %s723, %ws_bn_128_var_s78, %s368, %s369, %c128) {kcert.stage = "s78_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s719, %s722, %s723, %s55, %s56, %s721, %c1003520) {kcert.stage = "s79_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_3(%s721, %s57, %s724, %c1280) {kcert.stage = "s81_archived_conv_tf32"} : (memref<1003520xf32>, memref<147456xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s724, %ws_bn_20480_a_s82, %ws_bn_20480_b_s82, %c128) {kcert.stage = "s82_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s724, %ws_bn_20480_a_s82, %ws_bn_20480_b_s82, %s727, %s728, %ws_bn_128_var_s82, %s371, %s372, %c128) {kcert.stage = "s82_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s724, %s727, %s728, %s58, %s59, %s726, %c1003520) {kcert.stage = "s83_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s60, %s726, %s729, %c5120, %c784, %c128) {kcert.stage = "s85_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<1003520xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s729, %ws_bn_81920_a_s86, %ws_bn_81920_b_s86, %c512) {kcert.stage = "s86_archived_bn_stats_0"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s729, %ws_bn_81920_a_s86, %ws_bn_81920_b_s86, %s732, %s733, %ws_bn_512_var_s86, %c512) {kcert.stage = "s86_archived_bn_stats_1"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_0(%s374, %s375, %s732, %ws_bn_512_var_s86, %c512) {kcert.stage = "s86_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_8(%s729, %s732, %s733, %s61, %s62, %s716, %s731, %c4014080) {kcert.stage = "s87_archived_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_2(%s63, %s731, %s734, %c1280, %c784, %c512) {kcert.stage = "s90_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<4014080xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_3(%s734, %ws_bn_20480_a_s91, %ws_bn_20480_b_s91, %c128) {kcert.stage = "s91_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s734, %ws_bn_20480_a_s91, %ws_bn_20480_b_s91, %s737, %s738, %ws_bn_128_var_s91, %s377, %s378, %c128) {kcert.stage = "s91_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s734, %s737, %s738, %s64, %s65, %s736, %c1003520) {kcert.stage = "s92_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv2d_3(%s736, %s66, %s739, %c1280) {kcert.stage = "s94_archived_conv_tf32"} : (memref<1003520xf32>, memref<147456xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_3(%s739, %ws_bn_20480_a_s95, %ws_bn_20480_b_s95, %c128) {kcert.stage = "s95_archived_bn_stats_0"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s739, %ws_bn_20480_a_s95, %ws_bn_20480_b_s95, %s742, %s743, %ws_bn_128_var_s95, %s380, %s381, %c128) {kcert.stage = "s95_archived_bn_stats_1"} : (memref<1003520xf32>, memref<20480xf32>, memref<20480xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s739, %s742, %s743, %s67, %s68, %s741, %c1003520) {kcert.stage = "s96_archived_bn_apply"} : (memref<1003520xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_1(%s69, %s741, %s744, %c5120, %c784, %c128) {kcert.stage = "s98_archived_conv_1x1_tf32"} : (memref<65536xf32>, memref<1003520xf32>, memref<4014080xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_4(%s744, %ws_bn_81920_a_s99, %ws_bn_81920_b_s99, %c512) {kcert.stage = "s99_archived_bn_stats_0"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s744, %ws_bn_81920_a_s99, %ws_bn_81920_b_s99, %s747, %s748, %ws_bn_512_var_s99, %c512) {kcert.stage = "s99_archived_bn_stats_1"} : (memref<4014080xf32>, memref<81920xf32>, memref<81920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_0(%s383, %s384, %s747, %ws_bn_512_var_s99, %c512) {kcert.stage = "s99_archived_bn_stats_2"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_8(%s744, %s747, %s748, %s70, %s71, %s731, %s746, %c4014080) {kcert.stage = "s100_archived_bn_apply"} : (memref<4014080xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<4014080xf32>, memref<4014080xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_3(%s72, %s746, %s749, %c2560, %c784, %c512) {kcert.stage = "s103_archived_conv_1x1_tf32"} : (memref<131072xf32>, memref<4014080xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_6(%s749, %ws_bn_40960_a_s104, %ws_bn_40960_b_s104, %c256) {kcert.stage = "s104_archived_bn_stats_0"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_6(%s749, %ws_bn_40960_a_s104, %ws_bn_40960_b_s104, %s752, %s753, %ws_bn_256_var_s104, %s386, %s387, %c256) {kcert.stage = "s104_archived_bn_stats_1"} : (memref<2007040xf32>, memref<40960xf32>, memref<40960xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_9(%s749, %s752, %s753, %s73, %s74, %s751, %c2007040) {kcert.stage = "s105_archived_bn_apply"} : (memref<2007040xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_im2col_1(%s751, %ws_conv_col_4718592_s107, %c4718592) {kcert.stage = "s107_archived_conv_gemm_0"} : (memref<2007040xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s107, %s75, %ws_conv_part_1048576_s107, %c4096, %c256, %c1152) {kcert.stage = "s107_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s107, %s754, %c2560) {kcert.stage = "s107_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s754, %ws_bn_14336_a_s108, %ws_bn_14336_b_s108, %c256) {kcert.stage = "s108_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s754, %ws_bn_14336_a_s108, %ws_bn_14336_b_s108, %s757, %s758, %ws_bn_256_var_s108, %c256) {kcert.stage = "s108_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s389, %s390, %s757, %ws_bn_256_var_s108, %c256) {kcert.stage = "s108_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s754, %s757, %s758, %s76, %s77, %s756, %c501760) {kcert.stage = "s109_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s78, %s756, %s759, %c10240, %c196, %c256) {kcert.stage = "s111_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s759, %ws_bn_57344_a_s112, %ws_bn_57344_b_s112, %c1024) {kcert.stage = "s112_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s759, %ws_bn_57344_a_s112, %ws_bn_57344_b_s112, %s762, %s763, %ws_bn_1024_var_s112, %s392, %s393, %c1024) {kcert.stage = "s112_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_11(%s759, %s762, %s763, %s79, %s80, %s761, %c2007040) {kcert.stage = "s113_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv_im2col_2(%s746, %ws_conv_col_1048576_s114, %c1048576) {kcert.stage = "s114_archived_conv_gemm_0"} : (memref<4014080xf32>, memref<1048576xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_col_1048576_s114, %s81, %ws_conv_part_2097152_s114, %c2048, %c1024, %c512) {kcert.stage = "s114_archived_conv_gemm_1"} : (memref<1048576xf32>, memref<524288xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_2097152_s114, %s764, %c2007040) {kcert.stage = "s114_archived_conv_gemm_2"} : (memref<2097152xf32>, memref<2007040xf32>, index) -> ()
    func.call @bn_partials_shifted_8(%s764, %ws_bn_57344_a_s115, %ws_bn_57344_b_s115, %c1024) {kcert.stage = "s115_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s764, %ws_bn_57344_a_s115, %ws_bn_57344_b_s115, %s767, %s768, %ws_bn_1024_var_s115, %s395, %s396, %c1024) {kcert.stage = "s115_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_12(%s764, %s767, %s768, %s82, %s83, %s761, %c2007040) {kcert.stage = "s116_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s84, %s761, %s769, %c2560, %c196, %c1024) {kcert.stage = "s119_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s769, %ws_bn_14336_a_s120, %ws_bn_14336_b_s120, %c256) {kcert.stage = "s120_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s769, %ws_bn_14336_a_s120, %ws_bn_14336_b_s120, %s772, %s773, %ws_bn_256_var_s120, %c256) {kcert.stage = "s120_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s398, %s399, %s772, %ws_bn_256_var_s120, %c256) {kcert.stage = "s120_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s769, %s772, %s773, %s85, %s86, %s771, %c501760) {kcert.stage = "s121_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s771, %ws_conv_col_4718592_s123, %c4718592) {kcert.stage = "s123_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s123, %s87, %ws_conv_part_1048576_s123, %c4096, %c256, %c1152) {kcert.stage = "s123_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s123, %s774, %c2560) {kcert.stage = "s123_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s774, %ws_bn_14336_a_s124, %ws_bn_14336_b_s124, %c256) {kcert.stage = "s124_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s774, %ws_bn_14336_a_s124, %ws_bn_14336_b_s124, %s777, %s778, %ws_bn_256_var_s124, %c256) {kcert.stage = "s124_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s401, %s402, %s777, %ws_bn_256_var_s124, %c256) {kcert.stage = "s124_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s774, %s777, %s778, %s88, %s89, %s776, %c501760) {kcert.stage = "s125_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s90, %s776, %s779, %c10240, %c196, %c256) {kcert.stage = "s127_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s779, %ws_bn_57344_a_s128, %ws_bn_57344_b_s128, %c1024) {kcert.stage = "s128_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s779, %ws_bn_57344_a_s128, %ws_bn_57344_b_s128, %s782, %s783, %ws_bn_1024_var_s128, %s404, %s405, %c1024) {kcert.stage = "s128_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s779, %s782, %s783, %s91, %s92, %s761, %s781, %c2007040) {kcert.stage = "s129_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s93, %s781, %s784, %c2560, %c196, %c1024) {kcert.stage = "s132_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s784, %ws_bn_14336_a_s133, %ws_bn_14336_b_s133, %c256) {kcert.stage = "s133_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s784, %ws_bn_14336_a_s133, %ws_bn_14336_b_s133, %s787, %s788, %ws_bn_256_var_s133, %s407, %s408, %c256) {kcert.stage = "s133_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s784, %s787, %s788, %s94, %s95, %s786, %c501760) {kcert.stage = "s134_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s786, %ws_conv_col_4718592_s136, %c4718592) {kcert.stage = "s136_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s136, %s96, %ws_conv_part_1048576_s136, %c4096, %c256, %c1152) {kcert.stage = "s136_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s136, %s789, %c2560) {kcert.stage = "s136_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s789, %ws_bn_14336_a_s137, %ws_bn_14336_b_s137, %c256) {kcert.stage = "s137_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s789, %ws_bn_14336_a_s137, %ws_bn_14336_b_s137, %s792, %s793, %ws_bn_256_var_s137, %s410, %s411, %c256) {kcert.stage = "s137_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s789, %s792, %s793, %s97, %s98, %s791, %c501760) {kcert.stage = "s138_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s99, %s791, %s794, %c10240, %c196, %c256) {kcert.stage = "s140_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s794, %ws_bn_57344_a_s141, %ws_bn_57344_b_s141, %c1024) {kcert.stage = "s141_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s794, %ws_bn_57344_a_s141, %ws_bn_57344_b_s141, %s797, %s798, %ws_bn_1024_var_s141, %s413, %s414, %c1024) {kcert.stage = "s141_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s794, %s797, %s798, %s100, %s101, %s781, %s796, %c2007040) {kcert.stage = "s142_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s102, %s796, %s799, %c2560, %c196, %c1024) {kcert.stage = "s145_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s799, %ws_bn_14336_a_s146, %ws_bn_14336_b_s146, %c256) {kcert.stage = "s146_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s799, %ws_bn_14336_a_s146, %ws_bn_14336_b_s146, %s802, %s803, %ws_bn_256_var_s146, %s416, %s417, %c256) {kcert.stage = "s146_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s799, %s802, %s803, %s103, %s104, %s801, %c501760) {kcert.stage = "s147_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s801, %ws_conv_col_4718592_s149, %c4718592) {kcert.stage = "s149_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s149, %s105, %ws_conv_part_1048576_s149, %c4096, %c256, %c1152) {kcert.stage = "s149_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s149, %s804, %c2560) {kcert.stage = "s149_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s804, %ws_bn_14336_a_s150, %ws_bn_14336_b_s150, %c256) {kcert.stage = "s150_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s804, %ws_bn_14336_a_s150, %ws_bn_14336_b_s150, %s807, %s808, %ws_bn_256_var_s150, %c256) {kcert.stage = "s150_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s419, %s420, %s807, %ws_bn_256_var_s150, %c256) {kcert.stage = "s150_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s804, %s807, %s808, %s106, %s107, %s806, %c501760) {kcert.stage = "s151_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s108, %s806, %s809, %c10240, %c196, %c256) {kcert.stage = "s153_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s809, %ws_bn_57344_a_s154, %ws_bn_57344_b_s154, %c1024) {kcert.stage = "s154_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s809, %ws_bn_57344_a_s154, %ws_bn_57344_b_s154, %s812, %s813, %ws_bn_1024_var_s154, %s422, %s423, %c1024) {kcert.stage = "s154_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s809, %s812, %s813, %s109, %s110, %s796, %s811, %c2007040) {kcert.stage = "s155_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s111, %s811, %s814, %c2560, %c196, %c1024) {kcert.stage = "s158_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s814, %ws_bn_14336_a_s159, %ws_bn_14336_b_s159, %c256) {kcert.stage = "s159_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s814, %ws_bn_14336_a_s159, %ws_bn_14336_b_s159, %s817, %s818, %ws_bn_256_var_s159, %s425, %s426, %c256) {kcert.stage = "s159_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s814, %s817, %s818, %s112, %s113, %s816, %c501760) {kcert.stage = "s160_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s816, %ws_conv_col_4718592_s162, %c4718592) {kcert.stage = "s162_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s162, %s114, %ws_conv_part_1048576_s162, %c4096, %c256, %c1152) {kcert.stage = "s162_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s162, %s819, %c2560) {kcert.stage = "s162_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s819, %ws_bn_14336_a_s163, %ws_bn_14336_b_s163, %c256) {kcert.stage = "s163_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s819, %ws_bn_14336_a_s163, %ws_bn_14336_b_s163, %s822, %s823, %ws_bn_256_var_s163, %s428, %s429, %c256) {kcert.stage = "s163_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s819, %s822, %s823, %s115, %s116, %s821, %c501760) {kcert.stage = "s164_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s117, %s821, %s824, %c10240, %c196, %c256) {kcert.stage = "s166_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s824, %ws_bn_57344_a_s167, %ws_bn_57344_b_s167, %c1024) {kcert.stage = "s167_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s824, %ws_bn_57344_a_s167, %ws_bn_57344_b_s167, %s827, %s828, %ws_bn_1024_var_s167, %s431, %s432, %c1024) {kcert.stage = "s167_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s824, %s827, %s828, %s118, %s119, %s811, %s826, %c2007040) {kcert.stage = "s168_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s120, %s826, %s829, %c2560, %c196, %c1024) {kcert.stage = "s171_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s829, %ws_bn_14336_a_s172, %ws_bn_14336_b_s172, %c256) {kcert.stage = "s172_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s829, %ws_bn_14336_a_s172, %ws_bn_14336_b_s172, %s832, %s833, %ws_bn_256_var_s172, %c256) {kcert.stage = "s172_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s434, %s435, %s832, %ws_bn_256_var_s172, %c256) {kcert.stage = "s172_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s829, %s832, %s833, %s121, %s122, %s831, %c501760) {kcert.stage = "s173_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s831, %ws_conv_col_4718592_s175, %c4718592) {kcert.stage = "s175_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s175, %s123, %ws_conv_part_1048576_s175, %c4096, %c256, %c1152) {kcert.stage = "s175_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s175, %s834, %c2560) {kcert.stage = "s175_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s834, %ws_bn_14336_a_s176, %ws_bn_14336_b_s176, %c256) {kcert.stage = "s176_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s834, %ws_bn_14336_a_s176, %ws_bn_14336_b_s176, %s837, %s838, %ws_bn_256_var_s176, %c256) {kcert.stage = "s176_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s437, %s438, %s837, %ws_bn_256_var_s176, %c256) {kcert.stage = "s176_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s834, %s837, %s838, %s124, %s125, %s836, %c501760) {kcert.stage = "s177_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s126, %s836, %s839, %c10240, %c196, %c256) {kcert.stage = "s179_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s839, %ws_bn_57344_a_s180, %ws_bn_57344_b_s180, %c1024) {kcert.stage = "s180_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s839, %ws_bn_57344_a_s180, %ws_bn_57344_b_s180, %s842, %s843, %ws_bn_1024_var_s180, %s440, %s441, %c1024) {kcert.stage = "s180_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s839, %s842, %s843, %s127, %s128, %s826, %s841, %c2007040) {kcert.stage = "s181_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s129, %s841, %s844, %c2560, %c196, %c1024) {kcert.stage = "s184_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s844, %ws_bn_14336_a_s185, %ws_bn_14336_b_s185, %c256) {kcert.stage = "s185_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s844, %ws_bn_14336_a_s185, %ws_bn_14336_b_s185, %s847, %s848, %ws_bn_256_var_s185, %s443, %s444, %c256) {kcert.stage = "s185_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s844, %s847, %s848, %s130, %s131, %s846, %c501760) {kcert.stage = "s186_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s846, %ws_conv_col_4718592_s188, %c4718592) {kcert.stage = "s188_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s188, %s132, %ws_conv_part_1048576_s188, %c4096, %c256, %c1152) {kcert.stage = "s188_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s188, %s849, %c2560) {kcert.stage = "s188_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s849, %ws_bn_14336_a_s189, %ws_bn_14336_b_s189, %c256) {kcert.stage = "s189_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s849, %ws_bn_14336_a_s189, %ws_bn_14336_b_s189, %s852, %s853, %ws_bn_256_var_s189, %c256) {kcert.stage = "s189_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s446, %s447, %s852, %ws_bn_256_var_s189, %c256) {kcert.stage = "s189_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s849, %s852, %s853, %s133, %s134, %s851, %c501760) {kcert.stage = "s190_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s135, %s851, %s854, %c10240, %c196, %c256) {kcert.stage = "s192_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s854, %ws_bn_57344_a_s193, %ws_bn_57344_b_s193, %c1024) {kcert.stage = "s193_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s854, %ws_bn_57344_a_s193, %ws_bn_57344_b_s193, %s857, %s858, %ws_bn_1024_var_s193, %s449, %s450, %c1024) {kcert.stage = "s193_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s854, %s857, %s858, %s136, %s137, %s841, %s856, %c2007040) {kcert.stage = "s194_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s138, %s856, %s859, %c2560, %c196, %c1024) {kcert.stage = "s197_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s859, %ws_bn_14336_a_s198, %ws_bn_14336_b_s198, %c256) {kcert.stage = "s198_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s859, %ws_bn_14336_a_s198, %ws_bn_14336_b_s198, %s862, %s863, %ws_bn_256_var_s198, %c256) {kcert.stage = "s198_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s452, %s453, %s862, %ws_bn_256_var_s198, %c256) {kcert.stage = "s198_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s859, %s862, %s863, %s139, %s140, %s861, %c501760) {kcert.stage = "s199_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s861, %ws_conv_col_4718592_s201, %c4718592) {kcert.stage = "s201_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s201, %s141, %ws_conv_part_1048576_s201, %c4096, %c256, %c1152) {kcert.stage = "s201_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s201, %s864, %c2560) {kcert.stage = "s201_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s864, %ws_bn_14336_a_s202, %ws_bn_14336_b_s202, %c256) {kcert.stage = "s202_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s864, %ws_bn_14336_a_s202, %ws_bn_14336_b_s202, %s867, %s868, %ws_bn_256_var_s202, %c256) {kcert.stage = "s202_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s455, %s456, %s867, %ws_bn_256_var_s202, %c256) {kcert.stage = "s202_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s864, %s867, %s868, %s142, %s143, %s866, %c501760) {kcert.stage = "s203_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s144, %s866, %s869, %c10240, %c196, %c256) {kcert.stage = "s205_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s869, %ws_bn_57344_a_s206, %ws_bn_57344_b_s206, %c1024) {kcert.stage = "s206_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s869, %ws_bn_57344_a_s206, %ws_bn_57344_b_s206, %s872, %s873, %ws_bn_1024_var_s206, %s458, %s459, %c1024) {kcert.stage = "s206_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s869, %s872, %s873, %s145, %s146, %s856, %s871, %c2007040) {kcert.stage = "s207_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s147, %s871, %s874, %c2560, %c196, %c1024) {kcert.stage = "s210_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s874, %ws_bn_14336_a_s211, %ws_bn_14336_b_s211, %c256) {kcert.stage = "s211_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s874, %ws_bn_14336_a_s211, %ws_bn_14336_b_s211, %s877, %s878, %ws_bn_256_var_s211, %s461, %s462, %c256) {kcert.stage = "s211_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s874, %s877, %s878, %s148, %s149, %s876, %c501760) {kcert.stage = "s212_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s876, %ws_conv_col_4718592_s214, %c4718592) {kcert.stage = "s214_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s214, %s150, %ws_conv_part_1048576_s214, %c4096, %c256, %c1152) {kcert.stage = "s214_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s214, %s879, %c2560) {kcert.stage = "s214_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s879, %ws_bn_14336_a_s215, %ws_bn_14336_b_s215, %c256) {kcert.stage = "s215_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s879, %ws_bn_14336_a_s215, %ws_bn_14336_b_s215, %s882, %s883, %ws_bn_256_var_s215, %c256) {kcert.stage = "s215_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s464, %s465, %s882, %ws_bn_256_var_s215, %c256) {kcert.stage = "s215_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s879, %s882, %s883, %s151, %s152, %s881, %c501760) {kcert.stage = "s216_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s153, %s881, %s884, %c10240, %c196, %c256) {kcert.stage = "s218_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s884, %ws_bn_57344_a_s219, %ws_bn_57344_b_s219, %c1024) {kcert.stage = "s219_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s884, %ws_bn_57344_a_s219, %ws_bn_57344_b_s219, %s887, %s888, %ws_bn_1024_var_s219, %s467, %s468, %c1024) {kcert.stage = "s219_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s884, %s887, %s888, %s154, %s155, %s871, %s886, %c2007040) {kcert.stage = "s220_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s156, %s886, %s889, %c2560, %c196, %c1024) {kcert.stage = "s223_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s889, %ws_bn_14336_a_s224, %ws_bn_14336_b_s224, %c256) {kcert.stage = "s224_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s889, %ws_bn_14336_a_s224, %ws_bn_14336_b_s224, %s892, %s893, %ws_bn_256_var_s224, %s470, %s471, %c256) {kcert.stage = "s224_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s889, %s892, %s893, %s157, %s158, %s891, %c501760) {kcert.stage = "s225_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s891, %ws_conv_col_4718592_s227, %c4718592) {kcert.stage = "s227_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s227, %s159, %ws_conv_part_1048576_s227, %c4096, %c256, %c1152) {kcert.stage = "s227_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s227, %s894, %c2560) {kcert.stage = "s227_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s894, %ws_bn_14336_a_s228, %ws_bn_14336_b_s228, %c256) {kcert.stage = "s228_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s894, %ws_bn_14336_a_s228, %ws_bn_14336_b_s228, %s897, %s898, %ws_bn_256_var_s228, %c256) {kcert.stage = "s228_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s473, %s474, %s897, %ws_bn_256_var_s228, %c256) {kcert.stage = "s228_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s894, %s897, %s898, %s160, %s161, %s896, %c501760) {kcert.stage = "s229_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s162, %s896, %s899, %c10240, %c196, %c256) {kcert.stage = "s231_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s899, %ws_bn_57344_a_s232, %ws_bn_57344_b_s232, %c1024) {kcert.stage = "s232_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s899, %ws_bn_57344_a_s232, %ws_bn_57344_b_s232, %s902, %s903, %ws_bn_1024_var_s232, %s476, %s477, %c1024) {kcert.stage = "s232_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s899, %s902, %s903, %s163, %s164, %s886, %s901, %c2007040) {kcert.stage = "s233_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s165, %s901, %s904, %c2560, %c196, %c1024) {kcert.stage = "s236_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s904, %ws_bn_14336_a_s237, %ws_bn_14336_b_s237, %c256) {kcert.stage = "s237_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s904, %ws_bn_14336_a_s237, %ws_bn_14336_b_s237, %s907, %s908, %ws_bn_256_var_s237, %s479, %s480, %c256) {kcert.stage = "s237_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s904, %s907, %s908, %s166, %s167, %s906, %c501760) {kcert.stage = "s238_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s906, %ws_conv_col_4718592_s240, %c4718592) {kcert.stage = "s240_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s240, %s168, %ws_conv_part_1048576_s240, %c4096, %c256, %c1152) {kcert.stage = "s240_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s240, %s909, %c2560) {kcert.stage = "s240_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s909, %ws_bn_14336_a_s241, %ws_bn_14336_b_s241, %c256) {kcert.stage = "s241_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s909, %ws_bn_14336_a_s241, %ws_bn_14336_b_s241, %s912, %s913, %ws_bn_256_var_s241, %s482, %s483, %c256) {kcert.stage = "s241_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s909, %s912, %s913, %s169, %s170, %s911, %c501760) {kcert.stage = "s242_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s171, %s911, %s914, %c10240, %c196, %c256) {kcert.stage = "s244_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s914, %ws_bn_57344_a_s245, %ws_bn_57344_b_s245, %c1024) {kcert.stage = "s245_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s914, %ws_bn_57344_a_s245, %ws_bn_57344_b_s245, %s917, %s918, %ws_bn_1024_var_s245, %s485, %s486, %c1024) {kcert.stage = "s245_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s914, %s917, %s918, %s172, %s173, %s901, %s916, %c2007040) {kcert.stage = "s246_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s174, %s916, %s919, %c2560, %c196, %c1024) {kcert.stage = "s249_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s919, %ws_bn_14336_a_s250, %ws_bn_14336_b_s250, %c256) {kcert.stage = "s250_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s919, %ws_bn_14336_a_s250, %ws_bn_14336_b_s250, %s922, %s923, %ws_bn_256_var_s250, %c256) {kcert.stage = "s250_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s488, %s489, %s922, %ws_bn_256_var_s250, %c256) {kcert.stage = "s250_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s919, %s922, %s923, %s175, %s176, %s921, %c501760) {kcert.stage = "s251_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s921, %ws_conv_col_4718592_s253, %c4718592) {kcert.stage = "s253_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s253, %s177, %ws_conv_part_1048576_s253, %c4096, %c256, %c1152) {kcert.stage = "s253_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s253, %s924, %c2560) {kcert.stage = "s253_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s924, %ws_bn_14336_a_s254, %ws_bn_14336_b_s254, %c256) {kcert.stage = "s254_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s924, %ws_bn_14336_a_s254, %ws_bn_14336_b_s254, %s927, %s928, %ws_bn_256_var_s254, %c256) {kcert.stage = "s254_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s491, %s492, %s927, %ws_bn_256_var_s254, %c256) {kcert.stage = "s254_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s924, %s927, %s928, %s178, %s179, %s926, %c501760) {kcert.stage = "s255_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s180, %s926, %s929, %c10240, %c196, %c256) {kcert.stage = "s257_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s929, %ws_bn_57344_a_s258, %ws_bn_57344_b_s258, %c1024) {kcert.stage = "s258_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s929, %ws_bn_57344_a_s258, %ws_bn_57344_b_s258, %s932, %s933, %ws_bn_1024_var_s258, %s494, %s495, %c1024) {kcert.stage = "s258_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s929, %s932, %s933, %s181, %s182, %s916, %s931, %c2007040) {kcert.stage = "s259_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s183, %s931, %s934, %c2560, %c196, %c1024) {kcert.stage = "s262_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s934, %ws_bn_14336_a_s263, %ws_bn_14336_b_s263, %c256) {kcert.stage = "s263_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s934, %ws_bn_14336_a_s263, %ws_bn_14336_b_s263, %s937, %s938, %ws_bn_256_var_s263, %s497, %s498, %c256) {kcert.stage = "s263_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s934, %s937, %s938, %s184, %s185, %s936, %c501760) {kcert.stage = "s264_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s936, %ws_conv_col_4718592_s266, %c4718592) {kcert.stage = "s266_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s266, %s186, %ws_conv_part_1048576_s266, %c4096, %c256, %c1152) {kcert.stage = "s266_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s266, %s939, %c2560) {kcert.stage = "s266_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s939, %ws_bn_14336_a_s267, %ws_bn_14336_b_s267, %c256) {kcert.stage = "s267_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s939, %ws_bn_14336_a_s267, %ws_bn_14336_b_s267, %s942, %s943, %ws_bn_256_var_s267, %s500, %s501, %c256) {kcert.stage = "s267_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s939, %s942, %s943, %s187, %s188, %s941, %c501760) {kcert.stage = "s268_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s189, %s941, %s944, %c10240, %c196, %c256) {kcert.stage = "s270_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s944, %ws_bn_57344_a_s271, %ws_bn_57344_b_s271, %c1024) {kcert.stage = "s271_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s944, %ws_bn_57344_a_s271, %ws_bn_57344_b_s271, %s947, %s948, %ws_bn_1024_var_s271, %s503, %s504, %c1024) {kcert.stage = "s271_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s944, %s947, %s948, %s190, %s191, %s931, %s946, %c2007040) {kcert.stage = "s272_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s192, %s946, %s949, %c2560, %c196, %c1024) {kcert.stage = "s275_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s949, %ws_bn_14336_a_s276, %ws_bn_14336_b_s276, %c256) {kcert.stage = "s276_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s949, %ws_bn_14336_a_s276, %ws_bn_14336_b_s276, %s952, %s953, %ws_bn_256_var_s276, %c256) {kcert.stage = "s276_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s506, %s507, %s952, %ws_bn_256_var_s276, %c256) {kcert.stage = "s276_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s949, %s952, %s953, %s193, %s194, %s951, %c501760) {kcert.stage = "s277_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s951, %ws_conv_col_4718592_s279, %c4718592) {kcert.stage = "s279_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s279, %s195, %ws_conv_part_1048576_s279, %c4096, %c256, %c1152) {kcert.stage = "s279_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s279, %s954, %c2560) {kcert.stage = "s279_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s954, %ws_bn_14336_a_s280, %ws_bn_14336_b_s280, %c256) {kcert.stage = "s280_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s954, %ws_bn_14336_a_s280, %ws_bn_14336_b_s280, %s957, %s958, %ws_bn_256_var_s280, %c256) {kcert.stage = "s280_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s509, %s510, %s957, %ws_bn_256_var_s280, %c256) {kcert.stage = "s280_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s954, %s957, %s958, %s196, %s197, %s956, %c501760) {kcert.stage = "s281_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s198, %s956, %s959, %c10240, %c196, %c256) {kcert.stage = "s283_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s959, %ws_bn_57344_a_s284, %ws_bn_57344_b_s284, %c1024) {kcert.stage = "s284_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s959, %ws_bn_57344_a_s284, %ws_bn_57344_b_s284, %s962, %s963, %ws_bn_1024_var_s284, %s512, %s513, %c1024) {kcert.stage = "s284_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s959, %s962, %s963, %s199, %s200, %s946, %s961, %c2007040) {kcert.stage = "s285_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s201, %s961, %s964, %c2560, %c196, %c1024) {kcert.stage = "s288_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s964, %ws_bn_14336_a_s289, %ws_bn_14336_b_s289, %c256) {kcert.stage = "s289_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s964, %ws_bn_14336_a_s289, %ws_bn_14336_b_s289, %s967, %s968, %ws_bn_256_var_s289, %c256) {kcert.stage = "s289_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s515, %s516, %s967, %ws_bn_256_var_s289, %c256) {kcert.stage = "s289_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s964, %s967, %s968, %s202, %s203, %s966, %c501760) {kcert.stage = "s290_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s966, %ws_conv_col_4718592_s292, %c4718592) {kcert.stage = "s292_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s292, %s204, %ws_conv_part_1048576_s292, %c4096, %c256, %c1152) {kcert.stage = "s292_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s292, %s969, %c2560) {kcert.stage = "s292_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s969, %ws_bn_14336_a_s293, %ws_bn_14336_b_s293, %c256) {kcert.stage = "s293_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s969, %ws_bn_14336_a_s293, %ws_bn_14336_b_s293, %s972, %s973, %ws_bn_256_var_s293, %s518, %s519, %c256) {kcert.stage = "s293_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s969, %s972, %s973, %s205, %s206, %s971, %c501760) {kcert.stage = "s294_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s207, %s971, %s974, %c10240, %c196, %c256) {kcert.stage = "s296_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s974, %ws_bn_57344_a_s297, %ws_bn_57344_b_s297, %c1024) {kcert.stage = "s297_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s974, %ws_bn_57344_a_s297, %ws_bn_57344_b_s297, %s977, %s978, %ws_bn_1024_var_s297, %s521, %s522, %c1024) {kcert.stage = "s297_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s974, %s977, %s978, %s208, %s209, %s961, %s976, %c2007040) {kcert.stage = "s298_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s210, %s976, %s979, %c2560, %c196, %c1024) {kcert.stage = "s301_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s979, %ws_bn_14336_a_s302, %ws_bn_14336_b_s302, %c256) {kcert.stage = "s302_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s979, %ws_bn_14336_a_s302, %ws_bn_14336_b_s302, %s982, %s983, %ws_bn_256_var_s302, %s524, %s525, %c256) {kcert.stage = "s302_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s979, %s982, %s983, %s211, %s212, %s981, %c501760) {kcert.stage = "s303_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s981, %ws_conv_col_4718592_s305, %c4718592) {kcert.stage = "s305_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s305, %s213, %ws_conv_part_1048576_s305, %c4096, %c256, %c1152) {kcert.stage = "s305_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s305, %s984, %c2560) {kcert.stage = "s305_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s984, %ws_bn_14336_a_s306, %ws_bn_14336_b_s306, %c256) {kcert.stage = "s306_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s984, %ws_bn_14336_a_s306, %ws_bn_14336_b_s306, %s987, %s988, %ws_bn_256_var_s306, %s527, %s528, %c256) {kcert.stage = "s306_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s984, %s987, %s988, %s214, %s215, %s986, %c501760) {kcert.stage = "s307_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s216, %s986, %s989, %c10240, %c196, %c256) {kcert.stage = "s309_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s989, %ws_bn_57344_a_s310, %ws_bn_57344_b_s310, %c1024) {kcert.stage = "s310_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s989, %ws_bn_57344_a_s310, %ws_bn_57344_b_s310, %s992, %s993, %ws_bn_1024_var_s310, %s530, %s531, %c1024) {kcert.stage = "s310_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s989, %s992, %s993, %s217, %s218, %s976, %s991, %c2007040) {kcert.stage = "s311_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s219, %s991, %s994, %c2560, %c196, %c1024) {kcert.stage = "s314_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s994, %ws_bn_14336_a_s315, %ws_bn_14336_b_s315, %c256) {kcert.stage = "s315_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s994, %ws_bn_14336_a_s315, %ws_bn_14336_b_s315, %s997, %s998, %ws_bn_256_var_s315, %s533, %s534, %c256) {kcert.stage = "s315_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s994, %s997, %s998, %s220, %s221, %s996, %c501760) {kcert.stage = "s316_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s996, %ws_conv_col_4718592_s318, %c4718592) {kcert.stage = "s318_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s318, %s222, %ws_conv_part_1048576_s318, %c4096, %c256, %c1152) {kcert.stage = "s318_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s318, %s999, %c2560) {kcert.stage = "s318_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s999, %ws_bn_14336_a_s319, %ws_bn_14336_b_s319, %c256) {kcert.stage = "s319_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s999, %ws_bn_14336_a_s319, %ws_bn_14336_b_s319, %s1002, %s1003, %ws_bn_256_var_s319, %s536, %s537, %c256) {kcert.stage = "s319_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s999, %s1002, %s1003, %s223, %s224, %s1001, %c501760) {kcert.stage = "s320_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s225, %s1001, %s1004, %c10240, %c196, %c256) {kcert.stage = "s322_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1004, %ws_bn_57344_a_s323, %ws_bn_57344_b_s323, %c1024) {kcert.stage = "s323_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1004, %ws_bn_57344_a_s323, %ws_bn_57344_b_s323, %s1007, %s1008, %ws_bn_1024_var_s323, %s539, %s540, %c1024) {kcert.stage = "s323_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1004, %s1007, %s1008, %s226, %s227, %s991, %s1006, %c2007040) {kcert.stage = "s324_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s228, %s1006, %s1009, %c2560, %c196, %c1024) {kcert.stage = "s327_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s1009, %ws_bn_14336_a_s328, %ws_bn_14336_b_s328, %c256) {kcert.stage = "s328_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1009, %ws_bn_14336_a_s328, %ws_bn_14336_b_s328, %s1012, %s1013, %ws_bn_256_var_s328, %s542, %s543, %c256) {kcert.stage = "s328_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1009, %s1012, %s1013, %s229, %s230, %s1011, %c501760) {kcert.stage = "s329_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s1011, %ws_conv_col_4718592_s331, %c4718592) {kcert.stage = "s331_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s331, %s231, %ws_conv_part_1048576_s331, %c4096, %c256, %c1152) {kcert.stage = "s331_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s331, %s1014, %c2560) {kcert.stage = "s331_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s1014, %ws_bn_14336_a_s332, %ws_bn_14336_b_s332, %c256) {kcert.stage = "s332_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s1014, %ws_bn_14336_a_s332, %ws_bn_14336_b_s332, %s1017, %s1018, %ws_bn_256_var_s332, %c256) {kcert.stage = "s332_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s545, %s546, %s1017, %ws_bn_256_var_s332, %c256) {kcert.stage = "s332_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1014, %s1017, %s1018, %s232, %s233, %s1016, %c501760) {kcert.stage = "s333_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s234, %s1016, %s1019, %c10240, %c196, %c256) {kcert.stage = "s335_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1019, %ws_bn_57344_a_s336, %ws_bn_57344_b_s336, %c1024) {kcert.stage = "s336_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1019, %ws_bn_57344_a_s336, %ws_bn_57344_b_s336, %s1022, %s1023, %ws_bn_1024_var_s336, %s548, %s549, %c1024) {kcert.stage = "s336_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1019, %s1022, %s1023, %s235, %s236, %s1006, %s1021, %c2007040) {kcert.stage = "s337_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s237, %s1021, %s1024, %c2560, %c196, %c1024) {kcert.stage = "s340_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_9(%s1024, %ws_bn_14336_a_s341, %ws_bn_14336_b_s341, %c256) {kcert.stage = "s341_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1024, %ws_bn_14336_a_s341, %ws_bn_14336_b_s341, %s1027, %s1028, %ws_bn_256_var_s341, %s551, %s552, %c256) {kcert.stage = "s341_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1024, %s1027, %s1028, %s238, %s239, %s1026, %c501760) {kcert.stage = "s342_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s1026, %ws_conv_col_4718592_s344, %c4718592) {kcert.stage = "s344_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s344, %s240, %ws_conv_part_1048576_s344, %c4096, %c256, %c1152) {kcert.stage = "s344_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s344, %s1029, %c2560) {kcert.stage = "s344_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s1029, %ws_bn_14336_a_s345, %ws_bn_14336_b_s345, %c256) {kcert.stage = "s345_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1029, %ws_bn_14336_a_s345, %ws_bn_14336_b_s345, %s1032, %s1033, %ws_bn_256_var_s345, %s554, %s555, %c256) {kcert.stage = "s345_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1029, %s1032, %s1033, %s241, %s242, %s1031, %c501760) {kcert.stage = "s346_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s243, %s1031, %s1034, %c10240, %c196, %c256) {kcert.stage = "s348_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1034, %ws_bn_57344_a_s349, %ws_bn_57344_b_s349, %c1024) {kcert.stage = "s349_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1034, %ws_bn_57344_a_s349, %ws_bn_57344_b_s349, %s1037, %s1038, %ws_bn_1024_var_s349, %s557, %s558, %c1024) {kcert.stage = "s349_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1034, %s1037, %s1038, %s244, %s245, %s1021, %s1036, %c2007040) {kcert.stage = "s350_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s246, %s1036, %s1039, %c2560, %c196, %c1024) {kcert.stage = "s353_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s1039, %ws_bn_14336_a_s354, %ws_bn_14336_b_s354, %c256) {kcert.stage = "s354_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s1039, %ws_bn_14336_a_s354, %ws_bn_14336_b_s354, %s1042, %s1043, %ws_bn_256_var_s354, %c256) {kcert.stage = "s354_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s560, %s561, %s1042, %ws_bn_256_var_s354, %c256) {kcert.stage = "s354_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1039, %s1042, %s1043, %s247, %s248, %s1041, %c501760) {kcert.stage = "s355_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s1041, %ws_conv_col_4718592_s357, %c4718592) {kcert.stage = "s357_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s357, %s249, %ws_conv_part_1048576_s357, %c4096, %c256, %c1152) {kcert.stage = "s357_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s357, %s1044, %c2560) {kcert.stage = "s357_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s1044, %ws_bn_14336_a_s358, %ws_bn_14336_b_s358, %c256) {kcert.stage = "s358_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1044, %ws_bn_14336_a_s358, %ws_bn_14336_b_s358, %s1047, %s1048, %ws_bn_256_var_s358, %s563, %s564, %c256) {kcert.stage = "s358_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1044, %s1047, %s1048, %s250, %s251, %s1046, %c501760) {kcert.stage = "s359_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s252, %s1046, %s1049, %c10240, %c196, %c256) {kcert.stage = "s361_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1049, %ws_bn_57344_a_s362, %ws_bn_57344_b_s362, %c1024) {kcert.stage = "s362_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1049, %ws_bn_57344_a_s362, %ws_bn_57344_b_s362, %s1052, %s1053, %ws_bn_1024_var_s362, %s566, %s567, %c1024) {kcert.stage = "s362_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1049, %s1052, %s1053, %s253, %s254, %s1036, %s1051, %c2007040) {kcert.stage = "s363_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s255, %s1051, %s1054, %c2560, %c196, %c1024) {kcert.stage = "s366_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s1054, %ws_bn_14336_a_s367, %ws_bn_14336_b_s367, %c256) {kcert.stage = "s367_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1054, %ws_bn_14336_a_s367, %ws_bn_14336_b_s367, %s1057, %s1058, %ws_bn_256_var_s367, %s569, %s570, %c256) {kcert.stage = "s367_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1054, %s1057, %s1058, %s256, %s257, %s1056, %c501760) {kcert.stage = "s368_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s1056, %ws_conv_col_4718592_s370, %c4718592) {kcert.stage = "s370_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s370, %s258, %ws_conv_part_1048576_s370, %c4096, %c256, %c1152) {kcert.stage = "s370_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s370, %s1059, %c2560) {kcert.stage = "s370_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_9(%s1059, %ws_bn_14336_a_s371, %ws_bn_14336_b_s371, %c256) {kcert.stage = "s371_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1059, %ws_bn_14336_a_s371, %ws_bn_14336_b_s371, %s1062, %s1063, %ws_bn_256_var_s371, %s572, %s573, %c256) {kcert.stage = "s371_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1059, %s1062, %s1063, %s259, %s260, %s1061, %c501760) {kcert.stage = "s372_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s261, %s1061, %s1064, %c10240, %c196, %c256) {kcert.stage = "s374_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1064, %ws_bn_57344_a_s375, %ws_bn_57344_b_s375, %c1024) {kcert.stage = "s375_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1064, %ws_bn_57344_a_s375, %ws_bn_57344_b_s375, %s1067, %s1068, %ws_bn_1024_var_s375, %s575, %s576, %c1024) {kcert.stage = "s375_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1064, %s1067, %s1068, %s262, %s263, %s1051, %s1066, %c2007040) {kcert.stage = "s376_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s264, %s1066, %s1069, %c2560, %c196, %c1024) {kcert.stage = "s379_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s1069, %ws_bn_14336_a_s380, %ws_bn_14336_b_s380, %c256) {kcert.stage = "s380_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1069, %ws_bn_14336_a_s380, %ws_bn_14336_b_s380, %s1072, %s1073, %ws_bn_256_var_s380, %s578, %s579, %c256) {kcert.stage = "s380_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1069, %s1072, %s1073, %s265, %s266, %s1071, %c501760) {kcert.stage = "s381_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s1071, %ws_conv_col_4718592_s383, %c4718592) {kcert.stage = "s383_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s383, %s267, %ws_conv_part_1048576_s383, %c4096, %c256, %c1152) {kcert.stage = "s383_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s383, %s1074, %c2560) {kcert.stage = "s383_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s1074, %ws_bn_14336_a_s384, %ws_bn_14336_b_s384, %c256) {kcert.stage = "s384_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_7(%s1074, %ws_bn_14336_a_s384, %ws_bn_14336_b_s384, %s1077, %s1078, %ws_bn_256_var_s384, %c256) {kcert.stage = "s384_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s581, %s582, %s1077, %ws_bn_256_var_s384, %c256) {kcert.stage = "s384_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1074, %s1077, %s1078, %s268, %s269, %s1076, %c501760) {kcert.stage = "s385_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s270, %s1076, %s1079, %c10240, %c196, %c256) {kcert.stage = "s387_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1079, %ws_bn_57344_a_s388, %ws_bn_57344_b_s388, %c1024) {kcert.stage = "s388_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1079, %ws_bn_57344_a_s388, %ws_bn_57344_b_s388, %s1082, %s1083, %ws_bn_1024_var_s388, %s584, %s585, %c1024) {kcert.stage = "s388_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1079, %s1082, %s1083, %s271, %s272, %s1066, %s1081, %c2007040) {kcert.stage = "s389_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_5(%s273, %s1081, %s1084, %c2560, %c196, %c1024) {kcert.stage = "s392_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<2007040xf32>, memref<501760xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_7(%s1084, %ws_bn_14336_a_s393, %ws_bn_14336_b_s393, %c256) {kcert.stage = "s393_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1084, %ws_bn_14336_a_s393, %ws_bn_14336_b_s393, %s1087, %s1088, %ws_bn_256_var_s393, %s587, %s588, %c256) {kcert.stage = "s393_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1084, %s1087, %s1088, %s274, %s275, %s1086, %c501760) {kcert.stage = "s394_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv_im2col_3(%s1086, %ws_conv_col_4718592_s396, %c4718592) {kcert.stage = "s396_archived_conv_gemm_0"} : (memref<501760xf32>, memref<4718592xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_4718592_s396, %s276, %ws_conv_part_1048576_s396, %c4096, %c256, %c1152) {kcert.stage = "s396_archived_conv_gemm_1"} : (memref<4718592xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_1048576_s396, %s1089, %c2560) {kcert.stage = "s396_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<501760xf32>, index) -> ()
    func.call @bn_partials_shifted_7(%s1089, %ws_bn_14336_a_s397, %ws_bn_14336_b_s397, %c256) {kcert.stage = "s397_archived_bn_stats_0"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @bn_reduce_shifted_9(%s1089, %ws_bn_14336_a_s397, %ws_bn_14336_b_s397, %s1092, %s1093, %ws_bn_256_var_s397, %s590, %s591, %c256) {kcert.stage = "s397_archived_bn_stats_1"} : (memref<501760xf32>, memref<14336xf32>, memref<14336xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s1089, %s1092, %s1093, %s277, %s278, %s1091, %c501760) {kcert.stage = "s398_archived_bn_apply"} : (memref<501760xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<501760xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_4(%s279, %s1091, %s1094, %c10240, %c196, %c256) {kcert.stage = "s400_archived_conv_1x1_tf32"} : (memref<262144xf32>, memref<501760xf32>, memref<2007040xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_8(%s1094, %ws_bn_57344_a_s401, %ws_bn_57344_b_s401, %c1024) {kcert.stage = "s401_archived_bn_stats_0"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, index) -> ()
    func.call @bn_reduce_shifted_8(%s1094, %ws_bn_57344_a_s401, %ws_bn_57344_b_s401, %s1097, %s1098, %ws_bn_1024_var_s401, %s593, %s594, %c1024) {kcert.stage = "s401_archived_bn_stats_1"} : (memref<2007040xf32>, memref<57344xf32>, memref<57344xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @bn_apply_13(%s1094, %s1097, %s1098, %s280, %s281, %s1081, %s1096, %c2007040) {kcert.stage = "s402_archived_bn_apply"} : (memref<2007040xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<1024xf32>, memref<2007040xf32>, memref<2007040xf32>, index) -> ()
    func.call @conv1x1_tf32_batched_6(%s282, %s1096, %s1099, %c5120, %c196, %c1024) {kcert.stage = "s405_archived_conv_1x1_tf32"} : (memref<524288xf32>, memref<2007040xf32>, memref<1003520xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_10(%s1099, %ws_bn_28672_a_s406, %ws_bn_28672_b_s406, %c512) {kcert.stage = "s406_archived_bn_stats_0"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, index) -> ()
    func.call @bn_reduce_shifted_10(%s1099, %ws_bn_28672_a_s406, %ws_bn_28672_b_s406, %s1102, %s1103, %ws_bn_512_var_s406, %s596, %s597, %c512) {kcert.stage = "s406_archived_bn_stats_1"} : (memref<1003520xf32>, memref<28672xf32>, memref<28672xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_14(%s1099, %s1102, %s1103, %s283, %s284, %s1101, %c1003520) {kcert.stage = "s407_archived_bn_apply"} : (memref<1003520xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_im2col_4(%s1101, %ws_conv_col_2359296_s409, %c2359296) {kcert.stage = "s409_archived_conv_gemm_0"} : (memref<1003520xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_col_2359296_s409, %s285, %ws_conv_part_1048576_s409, %c2048, %c512, %c1152) {kcert.stage = "s409_archived_conv_gemm_1"} : (memref<2359296xf32>, memref<2359296xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_1048576_s409, %s1104, %c5120) {kcert.stage = "s409_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s1104, %ws_bn_17920_a_s410, %ws_bn_17920_b_s410, %c512) {kcert.stage = "s410_archived_bn_stats_0"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s1104, %ws_bn_17920_a_s410, %ws_bn_17920_b_s410, %s1107, %s1108, %ws_bn_512_var_s410, %s599, %s600, %c512) {kcert.stage = "s410_archived_bn_stats_1"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_15(%s1104, %s1107, %s1108, %s286, %s287, %s1106, %c250880) {kcert.stage = "s411_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_5(%s1106, %ws_conv_col_262144_s413, %c262144) {kcert.stage = "s413_archived_conv_gemm_0"} : (memref<250880xf32>, memref<262144xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_262144_s413, %s288, %ws_conv_part_1048576_s413, %c512, %c2048, %c512) {kcert.stage = "s413_archived_conv_gemm_1"} : (memref<262144xf32>, memref<1048576xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_4(%ws_conv_part_1048576_s413, %s1109, %c1003520) {kcert.stage = "s413_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_12(%s1109, %ws_bn_71680_a_s414, %ws_bn_71680_b_s414, %c2048) {kcert.stage = "s414_archived_bn_stats_0"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s1109, %ws_bn_71680_a_s414, %ws_bn_71680_b_s414, %s1112, %s1113, %ws_bn_2048_var_s414, %s602, %s603, %c2048) {kcert.stage = "s414_archived_bn_stats_1"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_16(%s1109, %s1112, %s1113, %s289, %s290, %s1111, %c1003520) {kcert.stage = "s415_archived_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_im2col_6(%s1096, %ws_conv_col_524288_s416, %c524288) {kcert.stage = "s416_archived_conv_gemm_0"} : (memref<2007040xf32>, memref<524288xf32>, index) -> ()
    func.call @split_partials_5(%ws_conv_col_524288_s416, %s291, %ws_conv_part_1048576_s416, %c512, %c2048, %c1024) {kcert.stage = "s416_archived_conv_gemm_1"} : (memref<524288xf32>, memref<2097152xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_4(%ws_conv_part_1048576_s416, %s1114, %c1003520) {kcert.stage = "s416_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_12(%s1114, %ws_bn_71680_a_s417, %ws_bn_71680_b_s417, %c2048) {kcert.stage = "s417_archived_bn_stats_0"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s1114, %ws_bn_71680_a_s417, %ws_bn_71680_b_s417, %s1117, %s1118, %ws_bn_2048_var_s417, %s605, %s606, %c2048) {kcert.stage = "s417_archived_bn_stats_1"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_17(%s1114, %s1117, %s1118, %s292, %s293, %s1111, %c1003520) {kcert.stage = "s418_archived_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_im2col_7(%s1111, %ws_conv_col_1048576_s421, %c1048576) {kcert.stage = "s421_archived_conv_gemm_0"} : (memref<1003520xf32>, memref<1048576xf32>, index) -> ()
    func.call @split_partials_6(%ws_conv_col_1048576_s421, %s294, %ws_conv_part_1048576_s421, %c2048, %c512, %c512) {kcert.stage = "s421_archived_conv_gemm_1"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_1048576_s421, %s1119, %c5120) {kcert.stage = "s421_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s1119, %ws_bn_17920_a_s422, %ws_bn_17920_b_s422, %c512) {kcert.stage = "s422_archived_bn_stats_0"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s1119, %ws_bn_17920_a_s422, %ws_bn_17920_b_s422, %s1122, %s1123, %ws_bn_512_var_s422, %s608, %s609, %c512) {kcert.stage = "s422_archived_bn_stats_1"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_15(%s1119, %s1122, %s1123, %s295, %s296, %s1121, %c250880) {kcert.stage = "s423_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_8(%s1121, %ws_conv_col_2359296_s425, %c2359296) {kcert.stage = "s425_archived_conv_gemm_0"} : (memref<250880xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_col_2359296_s425, %s297, %ws_conv_part_1048576_s425, %c2048, %c512, %c1152) {kcert.stage = "s425_archived_conv_gemm_1"} : (memref<2359296xf32>, memref<2359296xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_1048576_s425, %s1124, %c5120) {kcert.stage = "s425_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s1124, %ws_bn_17920_a_s426, %ws_bn_17920_b_s426, %c512) {kcert.stage = "s426_archived_bn_stats_0"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s1124, %ws_bn_17920_a_s426, %ws_bn_17920_b_s426, %s1127, %s1128, %ws_bn_512_var_s426, %s611, %s612, %c512) {kcert.stage = "s426_archived_bn_stats_1"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_15(%s1124, %s1127, %s1128, %s298, %s299, %s1126, %c250880) {kcert.stage = "s427_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_5(%s1126, %ws_conv_col_262144_s429, %c262144) {kcert.stage = "s429_archived_conv_gemm_0"} : (memref<250880xf32>, memref<262144xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_262144_s429, %s300, %ws_conv_part_1048576_s429, %c512, %c2048, %c512) {kcert.stage = "s429_archived_conv_gemm_1"} : (memref<262144xf32>, memref<1048576xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_4(%ws_conv_part_1048576_s429, %s1129, %c1003520) {kcert.stage = "s429_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_12(%s1129, %ws_bn_71680_a_s430, %ws_bn_71680_b_s430, %c2048) {kcert.stage = "s430_archived_bn_stats_0"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s1129, %ws_bn_71680_a_s430, %ws_bn_71680_b_s430, %s1132, %s1133, %ws_bn_2048_var_s430, %s614, %s615, %c2048) {kcert.stage = "s430_archived_bn_stats_1"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_18(%s1129, %s1132, %s1133, %s301, %s302, %s1111, %s1131, %c1003520) {kcert.stage = "s431_archived_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @conv_im2col_7(%s1131, %ws_conv_col_1048576_s434, %c1048576) {kcert.stage = "s434_archived_conv_gemm_0"} : (memref<1003520xf32>, memref<1048576xf32>, index) -> ()
    func.call @split_partials_6(%ws_conv_col_1048576_s434, %s303, %ws_conv_part_1048576_s434, %c2048, %c512, %c512) {kcert.stage = "s434_archived_conv_gemm_1"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_1048576_s434, %s1134, %c5120) {kcert.stage = "s434_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s1134, %ws_bn_17920_a_s435, %ws_bn_17920_b_s435, %c512) {kcert.stage = "s435_archived_bn_stats_0"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s1134, %ws_bn_17920_a_s435, %ws_bn_17920_b_s435, %s1137, %s1138, %ws_bn_512_var_s435, %s617, %s618, %c512) {kcert.stage = "s435_archived_bn_stats_1"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_15(%s1134, %s1137, %s1138, %s304, %s305, %s1136, %c250880) {kcert.stage = "s436_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_8(%s1136, %ws_conv_col_2359296_s438, %c2359296) {kcert.stage = "s438_archived_conv_gemm_0"} : (memref<250880xf32>, memref<2359296xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_col_2359296_s438, %s306, %ws_conv_part_1048576_s438, %c2048, %c512, %c1152) {kcert.stage = "s438_archived_conv_gemm_1"} : (memref<2359296xf32>, memref<2359296xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_1048576_s438, %s1139, %c5120) {kcert.stage = "s438_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<250880xf32>, index) -> ()
    func.call @bn_partials_shifted_11(%s1139, %ws_bn_17920_a_s439, %ws_bn_17920_b_s439, %c512) {kcert.stage = "s439_archived_bn_stats_0"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, index) -> ()
    func.call @bn_reduce_shifted_11(%s1139, %ws_bn_17920_a_s439, %ws_bn_17920_b_s439, %s1142, %s1143, %ws_bn_512_var_s439, %s620, %s621, %c512) {kcert.stage = "s439_archived_bn_stats_1"} : (memref<250880xf32>, memref<17920xf32>, memref<17920xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_15(%s1139, %s1142, %s1143, %s307, %s308, %s1141, %c250880) {kcert.stage = "s440_archived_bn_apply"} : (memref<250880xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<250880xf32>, index) -> ()
    func.call @conv_im2col_5(%s1141, %ws_conv_col_262144_s442, %c262144) {kcert.stage = "s442_archived_conv_gemm_0"} : (memref<250880xf32>, memref<262144xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_262144_s442, %s309, %ws_conv_part_1048576_s442, %c512, %c2048, %c512) {kcert.stage = "s442_archived_conv_gemm_1"} : (memref<262144xf32>, memref<1048576xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_reduce_4(%ws_conv_part_1048576_s442, %s1144, %c1003520) {kcert.stage = "s442_archived_conv_gemm_2"} : (memref<1048576xf32>, memref<1003520xf32>, index) -> ()
    func.call @bn_partials_shifted_12(%s1144, %ws_bn_71680_a_s443, %ws_bn_71680_b_s443, %c2048) {kcert.stage = "s443_archived_bn_stats_0"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, index) -> ()
    func.call @bn_reduce_shifted_12(%s1144, %ws_bn_71680_a_s443, %ws_bn_71680_b_s443, %s1147, %s1148, %ws_bn_2048_var_s443, %s623, %s624, %c2048) {kcert.stage = "s443_archived_bn_stats_1"} : (memref<1003520xf32>, memref<71680xf32>, memref<71680xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @bn_apply_18(%s1144, %s1147, %s1148, %s310, %s311, %s1131, %s1146, %c1003520) {kcert.stage = "s444_archived_bn_apply"} : (memref<1003520xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<2048xf32>, memref<1003520xf32>, memref<1003520xf32>, index) -> ()
    func.call @pool_0(%s1146, %s1149, %c10) {kcert.stage = "s447_archived_pool"} : (memref<1003520xf32>, memref<20480xf32>, index) -> ()
    func.call @l3_addmm(%s1149, %s312, %s1150, %s313, %c10, %c1000, %c2048) {kcert.stage = "s448_archived_gemm_tiles"} : (memref<20480xf32>, memref<2048000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_s2d_input(%x: memref<1505280xf32>, %y: memref<1587000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c115 = arith.constant 115 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c227 = arith.constant 227 : index
    %c221 = arith.constant 221 : index
    %c224 = arith.constant 224 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %j = arith.remui %i, %c115 : index
      %r1 = arith.divui %i, %c115 : index
      %ii = arith.remui %r1, %c115 : index
      %r2 = arith.divui %r1, %c115 : index
      %pw = arith.remui %r2, %c2 : index
      %r3 = arith.divui %r2, %c2 : index
      %ph = arith.remui %r3, %c2 : index
      %bc = arith.divui %r3, %c2 : index
      %hs = arith.muli %ii, %c2 : index
      %hh = arith.addi %hs, %ph : index
      %ws = arith.muli %j, %c2 : index
      %ww = arith.addi %ws, %pw : index
      %loh = arith.cmpi uge, %hh, %c3 : index
      %hih = arith.cmpi ult, %hh, %c227 : index
      %inh = arith.andi %loh, %hih : i1
      %sh = arith.addi %hh, %c221 : index
      %ch = arith.remui %sh, %c224 : index
      %low = arith.cmpi uge, %ww, %c3 : index
      %hiw = arith.cmpi ult, %ww, %c227 : index
      %inw = arith.andi %low, %hiw : i1
      %sw = arith.addi %ww, %c221 : index
      %cw = arith.remui %sw, %c224 : index
      %inside = arith.andi %inh, %inw : i1
      %chan = arith.muli %bc, %c50176 : index
      %rowo = arith.muli %ch, %c224 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %cw : index
      %xl = memref.load %x[%address] : memref<1505280xf32>
      %xv = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xv, %y[%i] : memref<1587000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_s2d_weight(%w: memref<9408xf32>, %out: memref<12288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c49 = arith.constant 49 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %kj = arith.remui %i, %c4 : index
      %r1 = arith.divui %i, %c4 : index
      %ki = arith.remui %r1, %c4 : index
      %r2 = arith.divui %r1, %c4 : index
      %pw = arith.remui %r2, %c2 : index
      %r3 = arith.divui %r2, %c2 : index
      %ph = arith.remui %r3, %c2 : index
      %occ = arith.divui %r3, %c2 : index
      %ks = arith.muli %ki, %c2 : index
      %kh = arith.addi %ks, %ph : index
      %ls = arith.muli %kj, %c2 : index
      %kw = arith.addi %ls, %pw : index
      %inh = arith.cmpi ult, %kh, %c7 : index
      %inw = arith.cmpi ult, %kw, %c7 : index
      %inside = arith.andi %inh, %inw : i1
      %ch = arith.remui %kh, %c7 : index
      %cw = arith.remui %kw, %c7 : index
      %a0 = arith.muli %occ, %c49 : index
      %a1 = arith.muli %ch, %c7 : index
      %a2 = arith.addi %a0, %a1 : index
      %address = arith.addi %a2, %cw : index
      %wl = memref.load %w[%address] : memref<9408xf32>
      %wv = arith.select %inside, %wl, %f00000000 : f32
      memref.store %wv, %out[%i] : memref<12288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<1587000xf32>, %weight: memref<12288xf32>, %output: memref<8028160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 13225 : index
    %batch_stride = arith.constant 158700 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 16 : index
    %kernel_w = arith.constant 4 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 115 : index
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
          %x = memref.load %input[%address] : memref<1587000xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<12288xf32>
          %next = math.fma %w, %x, %acc : f32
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

  func.func @conv2d_0(%input: memref<2007040xf32>, %weight: memref<4096xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 64 : index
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_0(%x: memref<2007040xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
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

  func.func @bn_apply_0(%x: memref<2007040xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<2007040xf32>, %count: index) {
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

  func.func @conv2d_1(%input: memref<2007040xf32>, %weight: memref<36864xf32>, %output: memref<2007040xf32>, %rows: index) {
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

  func.func @conv1x1_tf32_batched(%a: memref<16384xf32>, %b: memref<2007040xf32>, %c: memref<8028160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 3136 : index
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
          %av = memref.load %a[%a_index] : memref<16384xf32>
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
        memref.store %dot, %c[%c_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<8028160xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 802816 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 128 : index
    %per_plane = arith.constant 12 : index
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

  func.func @bn_reduce_shifted_1(%x: memref<8028160xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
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

  func.func @bn_apply_1(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @bn_apply_2(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv2d_2(%input: memref<8028160xf32>, %weight: memref<16384xf32>, %output: memref<2007040xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 802816 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 256 : index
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
          %x = memref.load %input[%address] : memref<8028160xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_3(%x: memref<8028160xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %operand0: memref<8028160xf32>, %y: memref<8028160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_0(%a: memref<32768xf32>, %b: memref<8028160xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 3136 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 802816 : index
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
          %bv = memref.load %b[%b_index] : memref<8028160xf32>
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
        %center = memref.load %x[%plane] : memref<4014080xf32>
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
          %p_v0 = memref.load %x[%p_a0] : memref<4014080xf32>
          %p_v1 = memref.load %x[%p_a1] : memref<4014080xf32>
          %p_v2 = memref.load %x[%p_a2] : memref<4014080xf32>
          %p_v3 = memref.load %x[%p_a3] : memref<4014080xf32>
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

  func.func @bn_apply_4(%x: memref<4014080xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<4014080xf32>, %count: index) {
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

  func.func @conv_im2col(%input: memref<4014080xf32>, %output: memref<9142272xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c10 = arith.constant 10 : index
    %c1152 = arith.constant 1152 : index
    %c28 = arith.constant 28 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %c401408 = arith.constant 401408 : index
    %c3136 = arith.constant 3136 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c1152 : index
      %bp = arith.divui %i, %c1152 : index
      %bq = arith.divui %bp, %c784 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c784 : index
      %oh = arith.divui %p, %c28 : index
      %ow = arith.remui %p, %c28 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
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
      %bb = arith.muli %b, %c401408 : index
      %chan = arith.muli %icl, %c3136 : index
      %rowo = arith.muli %ic_h, %c56 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<4014080xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<9142272xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<9142272xf32>, %b: memref<147456xf32>, %c: memref<1015808xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 1152 : index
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
          %av = memref.load %a[%a_index] : memref<9142272xf32>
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
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1015808xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<1015808xf32>, %out: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c784 : index
      %r = arith.divui %i, %c784 : index
      %channel = arith.remui %r, %c128 : index
      %b = arith.divui %r, %c128 : index
      %bp0 = arith.muli %b, %c784 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c128 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<1015808xf32>
      memref.store %v, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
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

  func.func @bn_reduce_shifted_3(%x: memref<1003520xf32>, %partial: memref<20480xf32>, %partial2: memref<20480xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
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

  func.func @bn_apply_5(%x: memref<1003520xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<1003520xf32>, %count: index) {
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

  func.func @conv1x1_tf32_batched_1(%a: memref<65536xf32>, %b: memref<1003520xf32>, %c: memref<4014080xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 784 : index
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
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
        memref.store %dot, %c[%c_index] : memref<4014080xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<4014080xf32>, %partial: memref<81920xf32>, %partial2: memref<81920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 401408 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 160 : index
    %per_plane = arith.constant 16 : index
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
        memref.store %t, %partial[%out_index] : memref<81920xf32>
        memref.store %t2, %partial2[%out_index] : memref<81920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<4014080xf32>, %partial: memref<81920xf32>, %partial2: memref<81920xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<4014080xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<81920xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<81920xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_0(%running_mean: memref<512xf32>, %running_var: memref<512xf32>, %save_mean: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<512xf32>
      %mean = memref.load %save_mean[%i] : memref<512xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<512xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<512xf32>
      %old_var = memref.load %running_var[%i] : memref<512xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<512xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_6(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_0(%input: memref<8028160xf32>, %output: memref<2031616xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c10 = arith.constant 10 : index
    %c256 = arith.constant 256 : index
    %c28 = arith.constant 28 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c802816 = arith.constant 802816 : index
    %c3136 = arith.constant 3136 : index
    %c56 = arith.constant 56 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c256 : index
      %bp = arith.divui %i, %c256 : index
      %bq = arith.divui %bp, %c784 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c784 : index
      %oh = arith.divui %p, %c28 : index
      %ow = arith.remui %p, %c28 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c802816 : index
      %chan = arith.muli %icl, %c3136 : index
      %rowo = arith.muli %pc_h, %c56 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<8028160xf32>
      memref.store %xl, %output[%i] : memref<2031616xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<2031616xf32>, %b: memref<131072xf32>, %c: memref<4063232xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<2031616xf32>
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
        memref.store %dot, %c[%c_index] : memref<4063232xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<4063232xf32>, %out: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c784 : index
      %r = arith.divui %i, %c784 : index
      %channel = arith.remui %r, %c512 : index
      %b = arith.divui %r, %c512 : index
      %bp0 = arith.muli %b, %c784 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c512 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<4063232xf32>
      memref.store %v, %out[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_7(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_2(%a: memref<65536xf32>, %b: memref<4014080xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 784 : index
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_3(%input: memref<1003520xf32>, %weight: memref<147456xf32>, %output: memref<1003520xf32>, %rows: index) {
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

  func.func @bn_partials_shifted_5(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 401408 : index
    %chunk = arith.constant 245 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 3 : index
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

  func.func @bn_reduce_shifted_5(%x: memref<4014080xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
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
        memref.store %mean, %save_mean[%slot_index] : memref<512xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<512xf32>
        memref.store %var, %variance[%slot_index] : memref<512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_8(%x: memref<4014080xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %operand0: memref<4014080xf32>, %y: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_3(%a: memref<131072xf32>, %b: memref<4014080xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 784 : index
    %rb = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<131072xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_6(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_6(%x: memref<2007040xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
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

  func.func @bn_apply_9(%x: memref<2007040xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<2007040xf32>, %count: index) {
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

  func.func @conv_im2col_1(%input: memref<2007040xf32>, %output: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c2304 = arith.constant 2304 : index
    %c14 = arith.constant 14 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %c200704 = arith.constant 200704 : index
    %c784 = arith.constant 784 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c2304 : index
      %bp = arith.divui %i, %c2304 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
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
      %bb = arith.muli %b, %c200704 : index
      %chan = arith.muli %icl, %c784 : index
      %rowo = arith.muli %ic_h, %c28 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<2007040xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<4718592xf32>, %b: memref<589824xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 2304 : index
    %rb = arith.constant 2048 : index
    %sb = arith.constant 1152 : index
    %sa = arith.constant 1152 : index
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
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_1(%w: memref<1048576xf32>, %out: memref<501760xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c256 = arith.constant 256 : index
    %c196 = arith.constant 196 : index
    %c524288 = arith.constant 524288 : index
    %c2 = arith.constant 2 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c256 : index
      %b = arith.divui %r, %c256 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c256 : index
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

  func.func @bn_partials_shifted_7(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_7(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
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

  func.func @bn_update_1(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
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

  func.func @bn_apply_10(%x: memref<501760xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<501760xf32>, %count: index) {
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

  func.func @conv1x1_tf32_batched_4(%a: memref<262144xf32>, %b: memref<501760xf32>, %c: memref<2007040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 1024 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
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
        memref.store %dot, %c[%c_index] : memref<2007040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_8(%x: memref<2007040xf32>, %partial: memref<57344xf32>, %partial2: memref<57344xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 35 : index
    %chunks = arith.constant 56 : index
    %per_plane = arith.constant 5 : index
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
        memref.store %t, %partial[%out_index] : memref<57344xf32>
        memref.store %t2, %partial2[%out_index] : memref<57344xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_8(%x: memref<2007040xf32>, %partial: memref<57344xf32>, %partial2: memref<57344xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %variance: memref<1024xf32>, %running_mean: memref<1024xf32>, %running_var: memref<1024xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<2007040xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<57344xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<57344xf32>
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

  func.func @bn_apply_11(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_2(%input: memref<4014080xf32>, %output: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c512 = arith.constant 512 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c401408 = arith.constant 401408 : index
    %c784 = arith.constant 784 : index
    %c28 = arith.constant 28 : index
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
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c401408 : index
      %chan = arith.muli %icl, %c784 : index
      %rowo = arith.muli %pc_h, %c28 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<4014080xf32>
      memref.store %xl, %output[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<1048576xf32>, %b: memref<524288xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<1048576xf32>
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
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_2(%w: memref<2097152xf32>, %out: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c196 : index
      %r = arith.divui %i, %c196 : index
      %channel = arith.remui %r, %c1024 : index
      %b = arith.divui %r, %c1024 : index
      %bp0 = arith.muli %b, %c196 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c1024 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<2097152xf32>
      memref.store %v, %out[%i] : memref<2007040xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_12(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 1024 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv1x1_tf32_batched_5(%a: memref<262144xf32>, %b: memref<2007040xf32>, %c: memref<501760xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 196 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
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
        memref.store %dot, %c[%c_index] : memref<501760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_im2col_3(%input: memref<501760xf32>, %output: memref<4718592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c10 = arith.constant 10 : index
    %c2304 = arith.constant 2304 : index
    %c14 = arith.constant 14 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c2304 : index
      %bp = arith.divui %i, %c2304 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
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
      %bb = arith.muli %b, %c50176 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<501760xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<4718592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_13(%x: memref<2007040xf32>, %save_mean: memref<1024xf32>, %save_invstd: memref<1024xf32>, %weight: memref<1024xf32>, %bias: memref<1024xf32>, %operand0: memref<2007040xf32>, %y: memref<2007040xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 1024 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @bn_reduce_shifted_9(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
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

  func.func @bn_partials_shifted_9(%x: memref<501760xf32>, %partial: memref<14336xf32>, %partial2: memref<14336xf32>, %count: index) {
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
          %p_k = arith.addi %chunk_base, %k : index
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

  func.func @conv1x1_tf32_batched_6(%a: memref<524288xf32>, %b: memref<2007040xf32>, %c: memref<1003520xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 196 : index
    %rb = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<524288xf32>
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
        memref.store %dot, %c[%c_index] : memref<1003520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_10(%x: memref<1003520xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_10(%x: memref<1003520xf32>, %partial: memref<28672xf32>, %partial2: memref<28672xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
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

  func.func @bn_apply_14(%x: memref<1003520xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<1003520xf32>, %count: index) {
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

  func.func @conv_im2col_4(%input: memref<1003520xf32>, %output: memref<2359296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c4608 = arith.constant 4608 : index
    %c7 = arith.constant 7 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %c100352 = arith.constant 100352 : index
    %c196 = arith.constant 196 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c4608 : index
      %bp = arith.divui %i, %c4608 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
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
      %bb = arith.muli %b, %c100352 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<1003520xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<2359296xf32>, %b: memref<2359296xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4608 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 4608 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 1152 : index
    %sa = arith.constant 1152 : index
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
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_3(%w: memref<1048576xf32>, %out: memref<250880xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c512 = arith.constant 512 : index
    %c49 = arith.constant 49 : index
    %c262144 = arith.constant 262144 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c512 : index
      %b = arith.divui %r, %c512 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c512 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c262144 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<1048576xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<250880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_11(%x: memref<250880xf32>, %partial: memref<17920xf32>, %partial2: memref<17920xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_11(%x: memref<250880xf32>, %partial: memref<17920xf32>, %partial2: memref<17920xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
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

  func.func @bn_apply_15(%x: memref<250880xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<250880xf32>, %count: index) {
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

  func.func @conv_im2col_5(%input: memref<250880xf32>, %output: memref<262144xf32>, %count: index) {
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

  func.func @split_partials_4(%a: memref<262144xf32>, %b: memref<1048576xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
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
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_4(%w: memref<1048576xf32>, %out: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c49 : index
      %r = arith.divui %i, %c49 : index
      %channel = arith.remui %r, %c2048 : index
      %b = arith.divui %r, %c2048 : index
      %bp0 = arith.muli %b, %c49 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c2048 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<1048576xf32>
      memref.store %v, %out[%i] : memref<1003520xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_12(%x: memref<1003520xf32>, %partial: memref<71680xf32>, %partial2: memref<71680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 100352 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 35 : index
    %per_plane = arith.constant 3 : index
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
        memref.store %t, %partial[%out_index] : memref<71680xf32>
        memref.store %t2, %partial2[%out_index] : memref<71680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_12(%x: memref<1003520xf32>, %partial: memref<71680xf32>, %partial2: memref<71680xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %variance: memref<2048xf32>, %running_mean: memref<2048xf32>, %running_var: memref<2048xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<1003520xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<71680xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<71680xf32>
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_16(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %weight: memref<2048xf32>, %bias: memref<2048xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_6(%input: memref<2007040xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c1024 = arith.constant 1024 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c200704 = arith.constant 200704 : index
    %c196 = arith.constant 196 : index
    %c14 = arith.constant 14 : index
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
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c200704 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %pc_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<2007040xf32>
      memref.store %xl, %output[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<524288xf32>, %b: memref<2097152xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 2048 : index
    %pb = arith.constant 1024 : index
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
          %av = memref.load %a[%a_index] : memref<524288xf32>
          %bv = memref.load %b[%b_index] : memref<2097152xf32>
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
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_17(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %weight: memref<2048xf32>, %bias: memref<2048xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_7(%input: memref<1003520xf32>, %output: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c2048 = arith.constant 2048 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c2048 : index
      %bp = arith.divui %i, %c2048 : index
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
      %bb = arith.muli %b, %c100352 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %pc_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<1003520xf32>
      memref.store %xl, %output[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_6(%a: memref<1048576xf32>, %b: memref<1048576xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 2048 : index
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
          %av = memref.load %a[%a_index] : memref<1048576xf32>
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

  func.func @conv_im2col_8(%input: memref<250880xf32>, %output: memref<2359296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c10 = arith.constant 10 : index
    %c4608 = arith.constant 4608 : index
    %c7 = arith.constant 7 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %c25088 = arith.constant 25088 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c4608 : index
      %bp = arith.divui %i, %c4608 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c10 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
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
      %bb = arith.muli %b, %c25088 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %ic_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<250880xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_18(%x: memref<1003520xf32>, %save_mean: memref<2048xf32>, %save_invstd: memref<2048xf32>, %weight: memref<2048xf32>, %bias: memref<2048xf32>, %operand0: memref<1003520xf32>, %y: memref<1003520xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 2048 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @l3_addmm(%a: memref<20480xf32>, %b: memref<2048000xf32>, %c: memref<10000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 2048 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<20480xf32>
          %bv = memref.load %b[%b_index] : memref<2048000xf32>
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
