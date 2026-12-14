module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s0: memref<92160xf32>, %s12: memref<240844800xf32>, %s1: memref<192xf32>, %s2: memref<46080xf32>, %s3: memref<96xf32>, %s4: memref<179712xf32>, %s5: memref<208xf32>, %s6: memref<7680xf32>, %s7: memref<16xf32>, %s8: memref<19200xf32>, %s9: memref<48xf32>, %s10: memref<30720xf32>, %s11: memref<64xf32>, %s21: memref<256901120xf32>) {
    %c921600 = arith.constant 921600 : index
    %c1920 = arith.constant 1920 : index
    %c50176 = arith.constant 50176 : index
    %c480 = arith.constant 480 : index
    %c96337920 = arith.constant 96337920 : index
    %c460800 = arith.constant 460800 : index
    %c960 = arith.constant 960 : index
    %c48168960 = arith.constant 48168960 : index
    %c193536 = arith.constant 193536 : index
    %c0 = arith.constant 0 : index
    %c320 = arith.constant 320 : index
    %c27648 = arith.constant 27648 : index
    %c16056320 = arith.constant 16056320 : index
    %c55296 = arith.constant 55296 : index
    %c32112640 = arith.constant 32112640 : index
    %c82944 = arith.constant 82944 : index
    %c110592 = arith.constant 110592 : index
    %c64225280 = arith.constant 64225280 : index
    %c138240 = arith.constant 138240 : index
    %c80281600 = arith.constant 80281600 : index
    %c165888 = arith.constant 165888 : index
    %c104366080 = arith.constant 104366080 : index
    %c76800 = arith.constant 76800 : index
    %c160 = arith.constant 160 : index
    %c8028160 = arith.constant 8028160 : index
    %c8317440 = arith.constant 8317440 : index
    %c24084480 = arith.constant 24084480 : index
    %c4800 = arith.constant 4800 : index
    %c307200 = arith.constant 307200 : index
    %c640 = arith.constant 640 : index
    %c9633792 = arith.constant 9633792 : index
    %c25690112 = arith.constant 25690112 : index
    %c19267584 = arith.constant 19267584 : index
    %c51380224 = arith.constant 51380224 : index
    %c28901376 = arith.constant 28901376 : index
    %c77070336 = arith.constant 77070336 : index
    %c38535168 = arith.constant 38535168 : index
    %c102760448 = arith.constant 102760448 : index
    %c128450560 = arith.constant 128450560 : index
    %c57802752 = arith.constant 57802752 : index
    %c154140672 = arith.constant 154140672 : index
    %c67436544 = arith.constant 67436544 : index
    %c179830784 = arith.constant 179830784 : index
    %c205520896 = arith.constant 205520896 : index
    %c86704128 = arith.constant 86704128 : index
    %c231211008 = arith.constant 231211008 : index
    %c10436608 = arith.constant 10436608 : index
    %c35323904 = arith.constant 35323904 : index
    %c20873216 = arith.constant 20873216 : index
    %c61014016 = arith.constant 61014016 : index
    %c31309824 = arith.constant 31309824 : index
    %c41746432 = arith.constant 41746432 : index
    %c112394240 = arith.constant 112394240 : index
    %c52183040 = arith.constant 52183040 : index
    %c138084352 = arith.constant 138084352 : index
    %c62619648 = arith.constant 62619648 : index
    %c163774464 = arith.constant 163774464 : index
    %c73056256 = arith.constant 73056256 : index
    %c189464576 = arith.constant 189464576 : index
    %c83492864 = arith.constant 83492864 : index
    %c215154688 = arith.constant 215154688 : index
    %c93929472 = arith.constant 93929472 : index
    %c240844800 = arith.constant 240844800 : index
    %c20070400 = arith.constant 20070400 : index
    %c2408448 = arith.constant 2408448 : index
    %c45760512 = arith.constant 45760512 : index
    %c4816896 = arith.constant 4816896 : index
    %c71450624 = arith.constant 71450624 : index
    %c7225344 = arith.constant 7225344 : index
    %c97140736 = arith.constant 97140736 : index
    %c122830848 = arith.constant 122830848 : index
    %c12042240 = arith.constant 12042240 : index
    %c148520960 = arith.constant 148520960 : index
    %c14450688 = arith.constant 14450688 : index
    %c174211072 = arith.constant 174211072 : index
    %c16859136 = arith.constant 16859136 : index
    %c199901184 = arith.constant 199901184 : index
    %c225591296 = arith.constant 225591296 : index
    %c21676032 = arith.constant 21676032 : index
    %c251281408 = arith.constant 251281408 : index
    %c22478848 = arith.constant 22478848 : index
    %c3211264 = arith.constant 3211264 : index
    %c6422528 = arith.constant 6422528 : index
    %c73859072 = arith.constant 73859072 : index
    %c99549184 = arith.constant 99549184 : index
    %c12845056 = arith.constant 12845056 : index
    %c125239296 = arith.constant 125239296 : index
    %c150929408 = arith.constant 150929408 : index
    %c176619520 = arith.constant 176619520 : index
    %c202309632 = arith.constant 202309632 : index
    %c227999744 = arith.constant 227999744 : index
    %c253689856 = arith.constant 253689856 : index
    %ws_conv_wrep_921600_s0 = memref.alloc() : memref<921600xf32>
    %s13 = memref.alloc() : memref<96337920xf32>
    %ws_conv_wrep_460800_s1 = memref.alloc() : memref<460800xf32>
    %s14 = memref.alloc() : memref<48168960xf32>
    %ws_conv_wgw_193536_s2 = memref.alloc() : memref<193536xf32>
    %ws_conv_wgy_112394240_s2 = memref.alloc() : memref<112394240xf32>
    %s15 = memref.alloc() : memref<104366080xf32>
    %ws_conv_wrep_76800_s3 = memref.alloc() : memref<76800xf32>
    %s16 = memref.alloc() : memref<8028160xf32>
    %ws_conv_pad_8317440_s4 = memref.alloc() : memref<8317440xf32>
    %s17 = memref.alloc() : memref<24084480xf32>
    %s18 = memref.alloc() : memref<240844800xf32>
    %ws_conv_wrep_307200_s6 = memref.alloc() : memref<307200xf32>
    %s20 = memref.alloc() : memref<32112640xf32>
    %sv_ws_conv_wgw_193536_s2_0 = memref.subview %ws_conv_wgw_193536_s2[%c0][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_0 = memref.subview %ws_conv_wgy_112394240_s2[%c0][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_193536_s2_27648 = memref.subview %ws_conv_wgw_193536_s2[%c27648][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_16056320 = memref.subview %ws_conv_wgy_112394240_s2[%c16056320][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_193536_s2_55296 = memref.subview %ws_conv_wgw_193536_s2[%c55296][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_32112640 = memref.subview %ws_conv_wgy_112394240_s2[%c32112640][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_193536_s2_82944 = memref.subview %ws_conv_wgw_193536_s2[%c82944][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_48168960 = memref.subview %ws_conv_wgy_112394240_s2[%c48168960][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_193536_s2_110592 = memref.subview %ws_conv_wgw_193536_s2[%c110592][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_64225280 = memref.subview %ws_conv_wgy_112394240_s2[%c64225280][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_193536_s2_138240 = memref.subview %ws_conv_wgw_193536_s2[%c138240][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_80281600 = memref.subview %ws_conv_wgy_112394240_s2[%c80281600][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_193536_s2_165888 = memref.subview %ws_conv_wgw_193536_s2[%c165888][27648][1] : memref<193536xf32> to memref<27648xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_112394240_s2_96337920 = memref.subview %ws_conv_wgy_112394240_s2[%c96337920][16056320][1] : memref<112394240xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_s13_0 = memref.subview %s13[%c0][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_0 = memref.subview %s21[%c0][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_9633792 = memref.subview %s13[%c9633792][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_25690112 = memref.subview %s21[%c25690112][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_19267584 = memref.subview %s13[%c19267584][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_51380224 = memref.subview %s21[%c51380224][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_28901376 = memref.subview %s13[%c28901376][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_77070336 = memref.subview %s21[%c77070336][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_38535168 = memref.subview %s13[%c38535168][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_102760448 = memref.subview %s21[%c102760448][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_48168960 = memref.subview %s13[%c48168960][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_128450560 = memref.subview %s21[%c128450560][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_57802752 = memref.subview %s13[%c57802752][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_154140672 = memref.subview %s21[%c154140672][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_67436544 = memref.subview %s13[%c67436544][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_179830784 = memref.subview %s21[%c179830784][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_77070336 = memref.subview %s13[%c77070336][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_205520896 = memref.subview %s21[%c205520896][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s13_86704128 = memref.subview %s13[%c86704128][9633792][1] : memref<96337920xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s21_231211008 = memref.subview %s21[%c231211008][9633792][1] : memref<256901120xf32> to memref<9633792xf32, strided<[1], offset: ?>>
    %sv_s15_0 = memref.subview %s15[%c0][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_9633792 = memref.subview %s21[%c9633792][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_10436608 = memref.subview %s15[%c10436608][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_35323904 = memref.subview %s21[%c35323904][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_20873216 = memref.subview %s15[%c20873216][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_61014016 = memref.subview %s21[%c61014016][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_31309824 = memref.subview %s15[%c31309824][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_86704128 = memref.subview %s21[%c86704128][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_41746432 = memref.subview %s15[%c41746432][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_112394240 = memref.subview %s21[%c112394240][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_52183040 = memref.subview %s15[%c52183040][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_138084352 = memref.subview %s21[%c138084352][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_62619648 = memref.subview %s15[%c62619648][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_163774464 = memref.subview %s21[%c163774464][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_73056256 = memref.subview %s15[%c73056256][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_189464576 = memref.subview %s21[%c189464576][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_83492864 = memref.subview %s15[%c83492864][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_215154688 = memref.subview %s21[%c215154688][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s15_93929472 = memref.subview %s15[%c93929472][10436608][1] : memref<104366080xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s21_240844800 = memref.subview %s21[%c240844800][10436608][1] : memref<256901120xf32> to memref<10436608xf32, strided<[1], offset: ?>>
    %sv_s17_0 = memref.subview %s17[%c0][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_20070400 = memref.subview %s21[%c20070400][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_2408448 = memref.subview %s17[%c2408448][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_45760512 = memref.subview %s21[%c45760512][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_4816896 = memref.subview %s17[%c4816896][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_71450624 = memref.subview %s21[%c71450624][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_7225344 = memref.subview %s17[%c7225344][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_97140736 = memref.subview %s21[%c97140736][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_9633792 = memref.subview %s17[%c9633792][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_122830848 = memref.subview %s21[%c122830848][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_12042240 = memref.subview %s17[%c12042240][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_148520960 = memref.subview %s21[%c148520960][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_14450688 = memref.subview %s17[%c14450688][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_174211072 = memref.subview %s21[%c174211072][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_16859136 = memref.subview %s17[%c16859136][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_199901184 = memref.subview %s21[%c199901184][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_19267584 = memref.subview %s17[%c19267584][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_225591296 = memref.subview %s21[%c225591296][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s17_21676032 = memref.subview %s17[%c21676032][2408448][1] : memref<24084480xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s21_251281408 = memref.subview %s21[%c251281408][2408448][1] : memref<256901120xf32> to memref<2408448xf32, strided<[1], offset: ?>>
    %sv_s20_0 = memref.subview %s20[%c0][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_22478848 = memref.subview %s21[%c22478848][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_3211264 = memref.subview %s20[%c3211264][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_48168960 = memref.subview %s21[%c48168960][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_6422528 = memref.subview %s20[%c6422528][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_73859072 = memref.subview %s21[%c73859072][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_9633792 = memref.subview %s20[%c9633792][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_99549184 = memref.subview %s21[%c99549184][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_12845056 = memref.subview %s20[%c12845056][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_125239296 = memref.subview %s21[%c125239296][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_16056320 = memref.subview %s20[%c16056320][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_150929408 = memref.subview %s21[%c150929408][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_19267584 = memref.subview %s20[%c19267584][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_176619520 = memref.subview %s21[%c176619520][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_22478848 = memref.subview %s20[%c22478848][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_202309632 = memref.subview %s21[%c202309632][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_25690112 = memref.subview %s20[%c25690112][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_227999744 = memref.subview %s21[%c227999744][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s20_28901376 = memref.subview %s20[%c28901376][3211264][1] : memref<32112640xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    %sv_s21_253689856 = memref.subview %s21[%c253689856][3211264][1] : memref<256901120xf32> to memref<3211264xf32, strided<[1], offset: ?>>
    func.call @conv_weight_replicate(%s0, %ws_conv_wrep_921600_s0, %c921600) {kcert.stage = "s0_archived_conv_grouped_gemm_0"} : (memref<92160xf32>, memref<921600xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_921600_s0, %s12, %s13, %c1920, %c50176, %c480) {kcert.stage = "s0_archived_conv_grouped_gemm_1"} : (memref<921600xf32>, memref<240844800xf32>, memref<96337920xf32>, index, index, index) -> ()
    func.call @conv_epilogue(%s13, %s1, %c96337920) {kcert.stage = "s0_archived_conv_grouped_gemm_2"} : (memref<96337920xf32>, memref<192xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s2, %ws_conv_wrep_460800_s1, %c460800) {kcert.stage = "s1_archived_conv_grouped_gemm_0"} : (memref<46080xf32>, memref<460800xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_460800_s1, %s12, %s14, %c960, %c50176, %c480) {kcert.stage = "s1_archived_conv_grouped_gemm_1"} : (memref<460800xf32>, memref<240844800xf32>, memref<48168960xf32>, index, index, index) -> ()
    func.call @conv_epilogue_0(%s14, %s3, %c48168960) {kcert.stage = "s1_archived_conv_grouped_gemm_2"} : (memref<48168960xf32>, memref<96xf32>, index) -> ()
    func.call @conv_winograd_weight(%s4, %ws_conv_wgw_193536_s2, %c193536) {kcert.stage = "s2_archived_conv_winograd_0"} : (memref<179712xf32>, memref<193536xf32>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_0, %sv_ws_conv_wgy_112394240_s2_0, %c320) {kcert.stage = "s2_archived_conv_winograd_1"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_27648, %sv_ws_conv_wgy_112394240_s2_16056320, %c320) {kcert.stage = "s2_archived_conv_winograd_2"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_55296, %sv_ws_conv_wgy_112394240_s2_32112640, %c320) {kcert.stage = "s2_archived_conv_winograd_3"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_82944, %sv_ws_conv_wgy_112394240_s2_48168960, %c320) {kcert.stage = "s2_archived_conv_winograd_4"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_110592, %sv_ws_conv_wgy_112394240_s2_64225280, %c320) {kcert.stage = "s2_archived_conv_winograd_5"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_138240, %sv_ws_conv_wgy_112394240_s2_80281600, %c320) {kcert.stage = "s2_archived_conv_winograd_6"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s14, %sv_ws_conv_wgw_193536_s2_165888, %sv_ws_conv_wgy_112394240_s2_96337920, %c320) {kcert.stage = "s2_archived_conv_winograd_7"} : (memref<48168960xf32>, memref<27648xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather(%ws_conv_wgy_112394240_s2, %s15, %s5, %c104366080) {kcert.stage = "s2_archived_conv_winograd_8"} : (memref<112394240xf32>, memref<104366080xf32>, memref<208xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s6, %ws_conv_wrep_76800_s3, %c76800) {kcert.stage = "s3_archived_conv_grouped_gemm_0"} : (memref<7680xf32>, memref<76800xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_76800_s3, %s12, %s16, %c160, %c50176, %c480) {kcert.stage = "s3_archived_conv_grouped_gemm_1"} : (memref<76800xf32>, memref<240844800xf32>, memref<8028160xf32>, index, index, index) -> ()
    func.call @conv_epilogue_1(%s16, %s7, %c8028160) {kcert.stage = "s3_archived_conv_grouped_gemm_2"} : (memref<8028160xf32>, memref<16xf32>, index) -> ()
    func.call @conv_pad(%s16, %ws_conv_pad_8317440_s4, %c8317440) {kcert.stage = "s4_archived_conv_direct_0"} : (memref<8028160xf32>, memref<8317440xf32>, index) -> ()
    func.call @conv2d(%ws_conv_pad_8317440_s4, %s8, %s17, %c480) {kcert.stage = "s4_archived_conv_direct_1"} : (memref<8317440xf32>, memref<19200xf32>, memref<24084480xf32>, index) -> ()
    func.call @conv_epilogue_2(%s17, %s9, %c24084480) {kcert.stage = "s4_archived_conv_direct_2"} : (memref<24084480xf32>, memref<48xf32>, index) -> ()
    func.call @pool(%s12, %s18, %c4800) {kcert.stage = "s5_archived_pool"} : (memref<240844800xf32>, memref<240844800xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s10, %ws_conv_wrep_307200_s6, %c307200) {kcert.stage = "s6_archived_conv_grouped_gemm_0"} : (memref<30720xf32>, memref<307200xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_307200_s6, %s18, %s20, %c640, %c50176, %c480) {kcert.stage = "s6_archived_conv_grouped_gemm_1"} : (memref<307200xf32>, memref<240844800xf32>, memref<32112640xf32>, index, index, index) -> ()
    func.call @conv_epilogue_3(%s20, %s11, %c32112640) {kcert.stage = "s6_archived_conv_grouped_gemm_2"} : (memref<32112640xf32>, memref<64xf32>, index) -> ()
    func.call @cat_copy(%sv_s13_0, %sv_s21_0, %c9633792) {kcert.stage = "s7_archived_cat_0"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_9633792, %sv_s21_25690112, %c9633792) {kcert.stage = "s7_archived_cat_1"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_19267584, %sv_s21_51380224, %c9633792) {kcert.stage = "s7_archived_cat_2"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_28901376, %sv_s21_77070336, %c9633792) {kcert.stage = "s7_archived_cat_3"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_38535168, %sv_s21_102760448, %c9633792) {kcert.stage = "s7_archived_cat_4"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_48168960, %sv_s21_128450560, %c9633792) {kcert.stage = "s7_archived_cat_5"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_57802752, %sv_s21_154140672, %c9633792) {kcert.stage = "s7_archived_cat_6"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_67436544, %sv_s21_179830784, %c9633792) {kcert.stage = "s7_archived_cat_7"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_77070336, %sv_s21_205520896, %c9633792) {kcert.stage = "s7_archived_cat_8"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy(%sv_s13_86704128, %sv_s21_231211008, %c9633792) {kcert.stage = "s7_archived_cat_9"} : (memref<9633792xf32, strided<[1], offset: ?>>, memref<9633792xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_0, %sv_s21_9633792, %c10436608) {kcert.stage = "s7_archived_cat_10"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_10436608, %sv_s21_35323904, %c10436608) {kcert.stage = "s7_archived_cat_11"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_20873216, %sv_s21_61014016, %c10436608) {kcert.stage = "s7_archived_cat_12"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_31309824, %sv_s21_86704128, %c10436608) {kcert.stage = "s7_archived_cat_13"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_41746432, %sv_s21_112394240, %c10436608) {kcert.stage = "s7_archived_cat_14"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_52183040, %sv_s21_138084352, %c10436608) {kcert.stage = "s7_archived_cat_15"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_62619648, %sv_s21_163774464, %c10436608) {kcert.stage = "s7_archived_cat_16"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_73056256, %sv_s21_189464576, %c10436608) {kcert.stage = "s7_archived_cat_17"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_83492864, %sv_s21_215154688, %c10436608) {kcert.stage = "s7_archived_cat_18"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_0(%sv_s15_93929472, %sv_s21_240844800, %c10436608) {kcert.stage = "s7_archived_cat_19"} : (memref<10436608xf32, strided<[1], offset: ?>>, memref<10436608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_0, %sv_s21_20070400, %c2408448) {kcert.stage = "s7_archived_cat_20"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_2408448, %sv_s21_45760512, %c2408448) {kcert.stage = "s7_archived_cat_21"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_4816896, %sv_s21_71450624, %c2408448) {kcert.stage = "s7_archived_cat_22"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_7225344, %sv_s21_97140736, %c2408448) {kcert.stage = "s7_archived_cat_23"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_9633792, %sv_s21_122830848, %c2408448) {kcert.stage = "s7_archived_cat_24"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_12042240, %sv_s21_148520960, %c2408448) {kcert.stage = "s7_archived_cat_25"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_14450688, %sv_s21_174211072, %c2408448) {kcert.stage = "s7_archived_cat_26"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_16859136, %sv_s21_199901184, %c2408448) {kcert.stage = "s7_archived_cat_27"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_19267584, %sv_s21_225591296, %c2408448) {kcert.stage = "s7_archived_cat_28"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_1(%sv_s17_21676032, %sv_s21_251281408, %c2408448) {kcert.stage = "s7_archived_cat_29"} : (memref<2408448xf32, strided<[1], offset: ?>>, memref<2408448xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_0, %sv_s21_22478848, %c3211264) {kcert.stage = "s7_archived_cat_30"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_3211264, %sv_s21_48168960, %c3211264) {kcert.stage = "s7_archived_cat_31"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_6422528, %sv_s21_73859072, %c3211264) {kcert.stage = "s7_archived_cat_32"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_9633792, %sv_s21_99549184, %c3211264) {kcert.stage = "s7_archived_cat_33"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_12845056, %sv_s21_125239296, %c3211264) {kcert.stage = "s7_archived_cat_34"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_16056320, %sv_s21_150929408, %c3211264) {kcert.stage = "s7_archived_cat_35"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_19267584, %sv_s21_176619520, %c3211264) {kcert.stage = "s7_archived_cat_36"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_22478848, %sv_s21_202309632, %c3211264) {kcert.stage = "s7_archived_cat_37"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_25690112, %sv_s21_227999744, %c3211264) {kcert.stage = "s7_archived_cat_38"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @cat_copy_2(%sv_s20_28901376, %sv_s21_253689856, %c3211264) {kcert.stage = "s7_archived_cat_39"} : (memref<3211264xf32, strided<[1], offset: ?>>, memref<3211264xf32, strided<[1], offset: ?>>, index) -> ()
    return
  }

  func.func @conv_weight_replicate(%input: memref<92160xf32>, %output: memref<921600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c92160 = arith.constant 92160 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c92160 : index
      %v = memref.load %input[%src] : memref<92160xf32>
      memref.store %v, %output[%i] : memref<921600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<921600xf32>, %b: memref<240844800xf32>, %c: memref<96337920xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 50176 : index
    %rb = arith.constant 192 : index
    %sb = arith.constant 24084480 : index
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
          %av = memref.load %a[%a_index] : memref<921600xf32>
          %bv = memref.load %b[%b_index] : memref<240844800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<96337920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<96337920xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c192 = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<96337920xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c192 : index
      %bv = memref.load %bias[%channel] : memref<192xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<96337920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_0(%input: memref<46080xf32>, %output: memref<460800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c46080 = arith.constant 46080 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c46080 : index
      %v = memref.load %input[%src] : memref<46080xf32>
      memref.store %v, %output[%i] : memref<460800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<460800xf32>, %b: memref<240844800xf32>, %c: memref<48168960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 50176 : index
    %rb = arith.constant 96 : index
    %sb = arith.constant 24084480 : index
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
          %av = memref.load %a[%a_index] : memref<460800xf32>
          %bv = memref.load %b[%b_index] : memref<240844800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<48168960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_0(%output: memref<48168960xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c96 = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<48168960xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c96 : index
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<48168960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_weight(%input: memref<179712xf32>, %output: memref<193536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c9 = arith.constant 9 : index
    %c96 = arith.constant 96 : index
    %c208 = arith.constant 208 : index
    %c8 = arith.constant 8 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c9 : index
      %r1 = arith.divui %i, %c9 : index
      %o = arith.remui %r1, %c32 : index
      %r2 = arith.divui %r1, %c32 : index
      %icl = arith.remui %r2, %c96 : index
      %s = arith.divui %r2, %c96 : index
      %oc0 = arith.muli %s, %c32 : index
      %oc = arith.addi %oc0, %o : index
      %real = arith.cmpi ult, %oc, %c208 : index
      %ocw = arith.remui %oc, %c208 : index
      %a0 = arith.muli %ocw, %c96 : index
      %a1 = arith.addi %a0, %icl : index
      %a2 = arith.muli %a1, %c9 : index
      %t1 = arith.addi %t, %one : index
      %t8 = arith.muli %t1, %c8 : index
      %ft = arith.remui %t8, %c9 : index
      %src = arith.addi %a2, %ft : index
      %v = memref.load %input[%src] : memref<179712xf32>
      %vp = arith.select %real, %v, %f00000000 : f32
      memref.store %vp, %output[%i] : memref<193536xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_transpose2d_winograd(%input: memref<48168960xf32>, %weight: memref<27648xf32, strided<[1], offset: ?>>, %output: memref<16056320xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %out_channels = arith.constant 32 : index
    %in_channels = arith.constant 96 : index
    %plane = arith.constant 50176 : index
    %width = arith.constant 224 : index
    %batch_stride = arith.constant 4816896 : index
    %out_length = arith.constant 50176 : index
    %out_w = arith.constant 224 : index
    %taps = arith.constant 9 : index
    %weight_stride = arith.constant 288 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 224 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 223 : index
    %tap4 = arith.constant 4 : index
    %tap5 = arith.constant 5 : index
    %tap6 = arith.constant 6 : index
    %tap7 = arith.constant 7 : index
    %tap8 = arith.constant 8 : index
    %zero_float = arith.constant 0.0 : f32
    %half = arith.constant 0.5 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %taps : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %ow = arith.remui %position, %out_w : index
        %oh = arith.divui %position, %out_w : index
        %th = arith.divui %oh, %two : index
        %h0 = arith.muli %th, %two : index
        %tw = arith.divui %ow, %two : index
        %w0 = arith.muli %tw, %two : index
        %ph0 = arith.addi %h0, %zero : index
        %loh0 = arith.cmpi uge, %ph0, %pad_h : index
        %hih0 = arith.cmpi ule, %ph0, %limit_h : index
        %inh0 = arith.andi %loh0, %hih0 : i1
        %sh0 = arith.addi %ph0, %shift_h : index
        %ch0 = arith.remui %sh0, %extent_h : index
        %oh0 = arith.muli %ch0, %width : index
        %ph1 = arith.addi %h0, %one : index
        %loh1 = arith.cmpi uge, %ph1, %pad_h : index
        %hih1 = arith.cmpi ule, %ph1, %limit_h : index
        %inh1 = arith.andi %loh1, %hih1 : i1
        %sh1 = arith.addi %ph1, %shift_h : index
        %ch1 = arith.remui %sh1, %extent_h : index
        %oh1 = arith.muli %ch1, %width : index
        %ph2 = arith.addi %h0, %two : index
        %loh2 = arith.cmpi uge, %ph2, %pad_h : index
        %hih2 = arith.cmpi ule, %ph2, %limit_h : index
        %inh2 = arith.andi %loh2, %hih2 : i1
        %sh2 = arith.addi %ph2, %shift_h : index
        %ch2 = arith.remui %sh2, %extent_h : index
        %oh2 = arith.muli %ch2, %width : index
        %ph3 = arith.addi %h0, %three : index
        %loh3 = arith.cmpi uge, %ph3, %pad_h : index
        %hih3 = arith.cmpi ule, %ph3, %limit_h : index
        %inh3 = arith.andi %loh3, %hih3 : i1
        %sh3 = arith.addi %ph3, %shift_h : index
        %ch3 = arith.remui %sh3, %extent_h : index
        %oh3 = arith.muli %ch3, %width : index
        %pw0 = arith.addi %w0, %zero : index
        %low0 = arith.cmpi uge, %pw0, %pad_w : index
        %hiw0 = arith.cmpi ule, %pw0, %limit_w : index
        %inw0 = arith.andi %low0, %hiw0 : i1
        %sw0 = arith.addi %pw0, %shift_w : index
        %cw0 = arith.remui %sw0, %extent_w : index
        %pw1 = arith.addi %w0, %one : index
        %low1 = arith.cmpi uge, %pw1, %pad_w : index
        %hiw1 = arith.cmpi ule, %pw1, %limit_w : index
        %inw1 = arith.andi %low1, %hiw1 : i1
        %sw1 = arith.addi %pw1, %shift_w : index
        %cw1 = arith.remui %sw1, %extent_w : index
        %pw2 = arith.addi %w0, %two : index
        %low2 = arith.cmpi uge, %pw2, %pad_w : index
        %hiw2 = arith.cmpi ule, %pw2, %limit_w : index
        %inw2 = arith.andi %low2, %hiw2 : i1
        %sw2 = arith.addi %pw2, %shift_w : index
        %cw2 = arith.remui %sw2, %extent_w : index
        %pw3 = arith.addi %w0, %three : index
        %low3 = arith.cmpi uge, %pw3, %pad_w : index
        %hiw3 = arith.cmpi ule, %pw3, %limit_w : index
        %inw3 = arith.andi %low3, %hiw3 : i1
        %sw3 = arith.addi %pw3, %shift_w : index
        %cw3 = arith.remui %sw3, %extent_w : index
        %in00 = arith.andi %inh0, %inw0 : i1
        %off00 = arith.addi %oh0, %cw0 : index
        %in01 = arith.andi %inh0, %inw1 : i1
        %off01 = arith.addi %oh0, %cw1 : index
        %in02 = arith.andi %inh0, %inw2 : i1
        %off02 = arith.addi %oh0, %cw2 : index
        %in03 = arith.andi %inh0, %inw3 : i1
        %off03 = arith.addi %oh0, %cw3 : index
        %in10 = arith.andi %inh1, %inw0 : i1
        %off10 = arith.addi %oh1, %cw0 : index
        %in11 = arith.andi %inh1, %inw1 : i1
        %off11 = arith.addi %oh1, %cw1 : index
        %in12 = arith.andi %inh1, %inw2 : i1
        %off12 = arith.addi %oh1, %cw2 : index
        %in13 = arith.andi %inh1, %inw3 : i1
        %off13 = arith.addi %oh1, %cw3 : index
        %in20 = arith.andi %inh2, %inw0 : i1
        %off20 = arith.addi %oh2, %cw0 : index
        %in21 = arith.andi %inh2, %inw1 : i1
        %off21 = arith.addi %oh2, %cw1 : index
        %in22 = arith.andi %inh2, %inw2 : i1
        %off22 = arith.addi %oh2, %cw2 : index
        %in23 = arith.andi %inh2, %inw3 : i1
        %off23 = arith.addi %oh2, %cw3 : index
        %in30 = arith.andi %inh3, %inw0 : i1
        %off30 = arith.addi %oh3, %cw0 : index
        %in31 = arith.andi %inh3, %inw1 : i1
        %off31 = arith.addi %oh3, %cw1 : index
        %in32 = arith.andi %inh3, %inw2 : i1
        %off32 = arith.addi %oh3, %cw2 : index
        %in33 = arith.andi %inh3, %inw3 : i1
        %off33 = arith.addi %oh3, %cw3 : index
        %m00, %m01, %m02, %m03, %m10, %m11, %m12, %m13, %m20, %m21, %m22, %m23, %m30, %m31, %m32, %m33 = scf.for %ic = %zero to %in_channels step %one iter_args(%acc00 = %zero_float, %acc01 = %zero_float, %acc02 = %zero_float, %acc03 = %zero_float, %acc10 = %zero_float, %acc11 = %zero_float, %acc12 = %zero_float, %acc13 = %zero_float, %acc20 = %zero_float, %acc21 = %zero_float, %acc22 = %zero_float, %acc23 = %zero_float, %acc30 = %zero_float, %acc31 = %zero_float, %acc32 = %zero_float, %acc33 = %zero_float) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %xr = arith.muli %ic, %plane : index
          %xb = arith.addi %base, %xr : index
          %wr = arith.muli %ic, %weight_stride : index
          %wb = arith.addi %weight_base, %wr : index
          %a00 = arith.addi %xb, %off00 : index
          %l00 = memref.load %input[%a00] : memref<48168960xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<48168960xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<48168960xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<48168960xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<48168960xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<48168960xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<48168960xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<48168960xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<48168960xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<48168960xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<48168960xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<48168960xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<48168960xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<48168960xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<48168960xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<48168960xf32>
          %d33 = arith.select %in33, %l33, %zero_float : f32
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
          %ga00 = arith.addi %wb, %tap8 : index
          %g00 = memref.load %weight[%ga00] : memref<27648xf32, strided<[1], offset: ?>>
          %ga01 = arith.addi %wb, %tap7 : index
          %g01 = memref.load %weight[%ga01] : memref<27648xf32, strided<[1], offset: ?>>
          %ga02 = arith.addi %wb, %tap6 : index
          %g02 = memref.load %weight[%ga02] : memref<27648xf32, strided<[1], offset: ?>>
          %ga10 = arith.addi %wb, %tap5 : index
          %g10 = memref.load %weight[%ga10] : memref<27648xf32, strided<[1], offset: ?>>
          %ga11 = arith.addi %wb, %tap4 : index
          %g11 = memref.load %weight[%ga11] : memref<27648xf32, strided<[1], offset: ?>>
          %ga12 = arith.addi %wb, %three : index
          %g12 = memref.load %weight[%ga12] : memref<27648xf32, strided<[1], offset: ?>>
          %ga20 = arith.addi %wb, %two : index
          %g20 = memref.load %weight[%ga20] : memref<27648xf32, strided<[1], offset: ?>>
          %ga21 = arith.addi %wb, %one : index
          %g21 = memref.load %weight[%ga21] : memref<27648xf32, strided<[1], offset: ?>>
          %ga22 = arith.addi %wb, %zero : index
          %g22 = memref.load %weight[%ga22] : memref<27648xf32, strided<[1], offset: ?>>
          %te0 = arith.addf %g00, %g20 : f32
          %tf10 = arith.addf %te0, %g10 : f32
          %t10 = arith.mulf %tf10, %half : f32
          %tf20 = arith.subf %te0, %g10 : f32
          %t20 = arith.mulf %tf20, %half : f32
          %te1 = arith.addf %g01, %g21 : f32
          %tf11 = arith.addf %te1, %g11 : f32
          %t11 = arith.mulf %tf11, %half : f32
          %tf21 = arith.subf %te1, %g11 : f32
          %t21 = arith.mulf %tf21, %half : f32
          %te2 = arith.addf %g02, %g22 : f32
          %tf12 = arith.addf %te2, %g12 : f32
          %t12 = arith.mulf %tf12, %half : f32
          %tf22 = arith.subf %te2, %g12 : f32
          %t22 = arith.mulf %tf22, %half : f32
          %ue0 = arith.addf %g00, %g02 : f32
          %uf01 = arith.addf %ue0, %g01 : f32
          %u01 = arith.mulf %uf01, %half : f32
          %uf02 = arith.subf %ue0, %g01 : f32
          %u02 = arith.mulf %uf02, %half : f32
          %ue1 = arith.addf %t10, %t12 : f32
          %uf11 = arith.addf %ue1, %t11 : f32
          %u11 = arith.mulf %uf11, %half : f32
          %uf12 = arith.subf %ue1, %t11 : f32
          %u12 = arith.mulf %uf12, %half : f32
          %ue2 = arith.addf %t20, %t22 : f32
          %uf21 = arith.addf %ue2, %t21 : f32
          %u21 = arith.mulf %uf21, %half : f32
          %uf22 = arith.subf %ue2, %t21 : f32
          %u22 = arith.mulf %uf22, %half : f32
          %ue3 = arith.addf %g20, %g22 : f32
          %uf31 = arith.addf %ue3, %g21 : f32
          %u31 = arith.mulf %uf31, %half : f32
          %uf32 = arith.subf %ue3, %g21 : f32
          %u32 = arith.mulf %uf32, %half : f32
          %n00 = math.fma %v00, %g00, %acc00 : f32
          %n01 = math.fma %v01, %u01, %acc01 : f32
          %n02 = math.fma %v02, %u02, %acc02 : f32
          %n03 = math.fma %v03, %g02, %acc03 : f32
          %n10 = math.fma %v10, %t10, %acc10 : f32
          %n11 = math.fma %v11, %u11, %acc11 : f32
          %n12 = math.fma %v12, %u12, %acc12 : f32
          %n13 = math.fma %v13, %t12, %acc13 : f32
          %n20 = math.fma %v20, %t20, %acc20 : f32
          %n21 = math.fma %v21, %u21, %acc21 : f32
          %n22 = math.fma %v22, %u22, %acc22 : f32
          %n23 = math.fma %v23, %t22, %acc23 : f32
          %n30 = math.fma %v30, %g20, %acc30 : f32
          %n31 = math.fma %v31, %u31, %acc31 : f32
          %n32 = math.fma %v32, %u32, %acc32 : f32
          %n33 = math.fma %v33, %g22, %acc33 : f32
          scf.yield %n00, %n01, %n02, %n03, %n10, %n11, %n12, %n13, %n20, %n21, %n22, %n23, %n30, %n31, %n32, %n33 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "k"}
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
        %pr = arith.remui %oh, %two : index
        %qr = arith.remui %ow, %two : index
        %p0 = arith.cmpi eq, %pr, %zero : index
        %q0 = arith.cmpi eq, %qr, %zero : index
        %yr0 = arith.select %q0, %y00, %y01 : f32
        %yr1 = arith.select %q0, %y10, %y11 : f32
        %y = arith.select %p0, %yr0, %yr1 : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %y, %output[%out_index] : memref<16056320xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather(%y: memref<112394240xf32>, %out: memref<104366080xf32>, %bias: memref<208xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c224 = arith.constant 224 : index
    %c208 = arith.constant 208 : index
    %c32 = arith.constant 32 : index
    %c320 = arith.constant 320 : index
    %c50176 = arith.constant 50176 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c224 : index
      %r1 = arith.divui %i, %c224 : index
      %oh = arith.remui %r1, %c224 : index
      %r2 = arith.divui %r1, %c224 : index
      %channel = arith.remui %r2, %c208 : index
      %b = arith.divui %r2, %c208 : index
      %s = arith.divui %channel, %c32 : index
      %o = arith.remui %channel, %c32 : index
      %q0 = arith.muli %s, %c320 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c50176 : index
      %p1 = arith.muli %oh, %c224 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<112394240xf32>
      %bv = memref.load %bias[%channel] : memref<208xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %out[%i] : memref<104366080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_1(%input: memref<7680xf32>, %output: memref<76800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7680 = arith.constant 7680 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c7680 : index
      %v = memref.load %input[%src] : memref<7680xf32>
      memref.store %v, %output[%i] : memref<76800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_1(%a: memref<76800xf32>, %b: memref<240844800xf32>, %c: memref<8028160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 50176 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 24084480 : index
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
          %av = memref.load %a[%a_index] : memref<76800xf32>
          %bv = memref.load %b[%b_index] : memref<240844800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8028160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_1(%output: memref<8028160xf32>, %bias: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<8028160xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c16 : index
      %bv = memref.load %bias[%channel] : memref<16xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<8028160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_pad(%input: memref<8028160xf32>, %output: memref<8317440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c51984 = arith.constant 51984 : index
    %c228 = arith.constant 228 : index
    %c2 = arith.constant 2 : index
    %c226 = arith.constant 226 : index
    %c222 = arith.constant 222 : index
    %c224 = arith.constant 224 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %bc = arith.divui %i, %c51984 : index
      %rest = arith.remui %i, %c51984 : index
      %oh = arith.divui %rest, %c228 : index
      %ow = arith.remui %rest, %c228 : index
      %pc_h = arith.addi %oh, %zero : index
      %lo_h = arith.cmpi uge, %pc_h, %c2 : index
      %hi_h = arith.cmpi ult, %pc_h, %c226 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c222 : index
      %ic_h = arith.remui %sh_h, %c224 : index
      %pc_w = arith.addi %ow, %zero : index
      %lo_w = arith.cmpi uge, %pc_w, %c2 : index
      %hi_w = arith.cmpi ult, %pc_w, %c226 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c222 : index
      %ic_w = arith.remui %sh_w, %c224 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c50176 : index
      %rowo = arith.muli %ic_h, %c224 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<8028160xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<8317440xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<8317440xf32>, %weight: memref<19200xf32>, %output: memref<24084480xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 48 : index
    %plane = arith.constant 51984 : index
    %batch_stride = arith.constant 831744 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 400 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 228 : index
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
          %x = memref.load %input[%address] : memref<8317440xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<19200xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<24084480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_2(%output: memref<24084480xf32>, %bias: memref<48xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c48 = arith.constant 48 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<24084480xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c48 : index
      %bv = memref.load %bias[%channel] : memref<48xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<24084480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<240844800xf32>, %output: memref<240844800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 224 : index
    %width = arith.constant 224 : index
    %plane = arith.constant 50176 : index
    %outputs = arith.constant 50176 : index
    %inner = arith.constant 50176 : index
    %outer_pitch = arith.constant 50176 : index
    %output_width = arith.constant 224 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 223 : index
    %bias_w = arith.constant 223 : index
    %twice_height = arith.constant 448 : index
    %twice_width = arith.constant 448 : index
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
          %loaded = memref.load %input[%address] : memref<240844800xf32>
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
        memref.store %result, %output[%out_index] : memref<240844800xf32>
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

  func.func @conv_grouped_gemm_2(%a: memref<307200xf32>, %b: memref<240844800xf32>, %c: memref<32112640xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 480 : index
    %n = arith.constant 50176 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 24084480 : index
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
          %bv = memref.load %b[%b_index] : memref<240844800xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_3(%output: memref<32112640xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<32112640xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_copy(%input: memref<9633792xf32, strided<[1], offset: ?>>, %output: memref<9633792xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x = memref.load %input[%i] : memref<9633792xf32, strided<[1], offset: ?>>
      memref.store %x, %output[%i] : memref<9633792xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_copy_0(%input: memref<10436608xf32, strided<[1], offset: ?>>, %output: memref<10436608xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x = memref.load %input[%i] : memref<10436608xf32, strided<[1], offset: ?>>
      memref.store %x, %output[%i] : memref<10436608xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_copy_1(%input: memref<2408448xf32, strided<[1], offset: ?>>, %output: memref<2408448xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x = memref.load %input[%i] : memref<2408448xf32, strided<[1], offset: ?>>
      memref.store %x, %output[%i] : memref<2408448xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_copy_2(%input: memref<3211264xf32, strided<[1], offset: ?>>, %output: memref<3211264xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x = memref.load %input[%i] : memref<3211264xf32, strided<[1], offset: ?>>
      memref.store %x, %output[%i] : memref<3211264xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }
}
