module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s0: memref<9600xf32>, %s24: memref<120422400xf32>, %s14: memref<1xi64>, %s17: memref<1xi64>, %s20: memref<1xi64>, %s23: memref<1xi64>, %s12: memref<120xf32>, %s13: memref<120xf32>, %s1: memref<120xf32>, %s2: memref<120xf32>, %s3: memref<1080xf32>, %s15: memref<120xf32>, %s16: memref<120xf32>, %s4: memref<120xf32>, %s5: memref<120xf32>, %s36: memref<60211200xf32>, %s6: memref<19200xf32>, %s18: memref<480xf32>, %s19: memref<480xf32>, %s7: memref<480xf32>, %s8: memref<480xf32>, %s42: memref<240844800xf32>, %s9: memref<115200xf32>, %s21: memref<480xf32>, %s22: memref<480xf32>, %s10: memref<480xf32>, %s11: memref<480xf32>) {
    %c96000 = arith.constant 96000 : index
    %c1200 = arith.constant 1200 : index
    %c50176 = arith.constant 50176 : index
    %c80 = arith.constant 80 : index
    %c1 = arith.constant 1 : index
    %c120 = arith.constant 120 : index
    %c60211200 = arith.constant 60211200 : index
    %c0 = arith.constant 0 : index
    %c160 = arith.constant 160 : index
    %c40 = arith.constant 40 : index
    %c6400 = arith.constant 6400 : index
    %c2007040 = arith.constant 2007040 : index
    %c8028160 = arith.constant 8028160 : index
    %c12800 = arith.constant 12800 : index
    %c4014080 = arith.constant 4014080 : index
    %c16056320 = arith.constant 16056320 : index
    %c6021120 = arith.constant 6021120 : index
    %c24084480 = arith.constant 24084480 : index
    %c32112640 = arith.constant 32112640 : index
    %c10035200 = arith.constant 10035200 : index
    %c40140800 = arith.constant 40140800 : index
    %c12042240 = arith.constant 12042240 : index
    %c48168960 = arith.constant 48168960 : index
    %c14049280 = arith.constant 14049280 : index
    %c56197120 = arith.constant 56197120 : index
    %c64225280 = arith.constant 64225280 : index
    %c18063360 = arith.constant 18063360 : index
    %c72253440 = arith.constant 72253440 : index
    %c20070400 = arith.constant 20070400 : index
    %c80281600 = arith.constant 80281600 : index
    %c22077440 = arith.constant 22077440 : index
    %c88309760 = arith.constant 88309760 : index
    %c96337920 = arith.constant 96337920 : index
    %c26091520 = arith.constant 26091520 : index
    %c104366080 = arith.constant 104366080 : index
    %c28098560 = arith.constant 28098560 : index
    %c112394240 = arith.constant 112394240 : index
    %c30105600 = arith.constant 30105600 : index
    %c120422400 = arith.constant 120422400 : index
    %c128450560 = arith.constant 128450560 : index
    %c34119680 = arith.constant 34119680 : index
    %c136478720 = arith.constant 136478720 : index
    %c36126720 = arith.constant 36126720 : index
    %c144506880 = arith.constant 144506880 : index
    %c38133760 = arith.constant 38133760 : index
    %c152535040 = arith.constant 152535040 : index
    %c160563200 = arith.constant 160563200 : index
    %c42147840 = arith.constant 42147840 : index
    %c168591360 = arith.constant 168591360 : index
    %c44154880 = arith.constant 44154880 : index
    %c176619520 = arith.constant 176619520 : index
    %c46161920 = arith.constant 46161920 : index
    %c184647680 = arith.constant 184647680 : index
    %c192675840 = arith.constant 192675840 : index
    %c50176000 = arith.constant 50176000 : index
    %c200704000 = arith.constant 200704000 : index
    %c52183040 = arith.constant 52183040 : index
    %c208732160 = arith.constant 208732160 : index
    %c54190080 = arith.constant 54190080 : index
    %c216760320 = arith.constant 216760320 : index
    %c224788480 = arith.constant 224788480 : index
    %c58204160 = arith.constant 58204160 : index
    %c232816640 = arith.constant 232816640 : index
    %c480 = arith.constant 480 : index
    %c240844800 = arith.constant 240844800 : index
    %c4800 = arith.constant 4800 : index
    %c240 = arith.constant 240 : index
    %ws_conv_wrep_96000_s0 = memref.alloc() : memref<96000xf32>
    %s25 = memref.alloc() : memref<60211200xf32>
    %ws_bn_61440_a_s2 = memref.alloc() : memref<61440xf32>
    %ws_bn_61440_b_s2 = memref.alloc() : memref<61440xf32>
    %s28 = memref.alloc() : memref<120xf32>
    %s29 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s2 = memref.alloc() : memref<120xf32>
    %s30 = memref.alloc() : memref<60211200xf32>
    %s31 = memref.alloc() : memref<60211200xf32>
    %ws_bn_61440_a_s6 = memref.alloc() : memref<61440xf32>
    %ws_bn_61440_b_s6 = memref.alloc() : memref<61440xf32>
    %s34 = memref.alloc() : memref<120xf32>
    %s35 = memref.alloc() : memref<120xf32>
    %ws_bn_120_var_s6 = memref.alloc() : memref<120xf32>
    %s33 = memref.alloc() : memref<60211200xf32>
    %s37 = memref.alloc() : memref<240844800xf32>
    %ws_bn_122880_a_s10 = memref.alloc() : memref<122880xf32>
    %ws_bn_122880_b_s10 = memref.alloc() : memref<122880xf32>
    %s40 = memref.alloc() : memref<480xf32>
    %s41 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s10 = memref.alloc() : memref<480xf32>
    %s43 = memref.alloc() : memref<240844800xf32>
    %ws_bn_122880_a_s14 = memref.alloc() : memref<122880xf32>
    %ws_bn_122880_b_s14 = memref.alloc() : memref<122880xf32>
    %s46 = memref.alloc() : memref<480xf32>
    %s47 = memref.alloc() : memref<480xf32>
    %ws_bn_480_var_s14 = memref.alloc() : memref<480xf32>
    %sv_s6_0 = memref.subview %s6[%c0][6400][1] : memref<19200xf32> to memref<6400xf32, strided<[1], offset: ?>>
    %sv_s36_0 = memref.subview %s36[%c0][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_0 = memref.subview %s37[%c0][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s6_6400 = memref.subview %s6[%c6400][6400][1] : memref<19200xf32> to memref<6400xf32, strided<[1], offset: ?>>
    %sv_s36_2007040 = memref.subview %s36[%c2007040][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_8028160 = memref.subview %s37[%c8028160][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s6_12800 = memref.subview %s6[%c12800][6400][1] : memref<19200xf32> to memref<6400xf32, strided<[1], offset: ?>>
    %sv_s36_4014080 = memref.subview %s36[%c4014080][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_16056320 = memref.subview %s37[%c16056320][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_6021120 = memref.subview %s36[%c6021120][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_24084480 = memref.subview %s37[%c24084480][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_8028160 = memref.subview %s36[%c8028160][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_32112640 = memref.subview %s37[%c32112640][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_10035200 = memref.subview %s36[%c10035200][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_40140800 = memref.subview %s37[%c40140800][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_12042240 = memref.subview %s36[%c12042240][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_48168960 = memref.subview %s37[%c48168960][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_14049280 = memref.subview %s36[%c14049280][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_56197120 = memref.subview %s37[%c56197120][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_16056320 = memref.subview %s36[%c16056320][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_64225280 = memref.subview %s37[%c64225280][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_18063360 = memref.subview %s36[%c18063360][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_72253440 = memref.subview %s37[%c72253440][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_20070400 = memref.subview %s36[%c20070400][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_80281600 = memref.subview %s37[%c80281600][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_22077440 = memref.subview %s36[%c22077440][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_88309760 = memref.subview %s37[%c88309760][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_24084480 = memref.subview %s36[%c24084480][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_96337920 = memref.subview %s37[%c96337920][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_26091520 = memref.subview %s36[%c26091520][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_104366080 = memref.subview %s37[%c104366080][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_28098560 = memref.subview %s36[%c28098560][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_112394240 = memref.subview %s37[%c112394240][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_30105600 = memref.subview %s36[%c30105600][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_120422400 = memref.subview %s37[%c120422400][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_32112640 = memref.subview %s36[%c32112640][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_128450560 = memref.subview %s37[%c128450560][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_34119680 = memref.subview %s36[%c34119680][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_136478720 = memref.subview %s37[%c136478720][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_36126720 = memref.subview %s36[%c36126720][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_144506880 = memref.subview %s37[%c144506880][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_38133760 = memref.subview %s36[%c38133760][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_152535040 = memref.subview %s37[%c152535040][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_40140800 = memref.subview %s36[%c40140800][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_160563200 = memref.subview %s37[%c160563200][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_42147840 = memref.subview %s36[%c42147840][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_168591360 = memref.subview %s37[%c168591360][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_44154880 = memref.subview %s36[%c44154880][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_176619520 = memref.subview %s37[%c176619520][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_46161920 = memref.subview %s36[%c46161920][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_184647680 = memref.subview %s37[%c184647680][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_48168960 = memref.subview %s36[%c48168960][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_192675840 = memref.subview %s37[%c192675840][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_50176000 = memref.subview %s36[%c50176000][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_200704000 = memref.subview %s37[%c200704000][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_52183040 = memref.subview %s36[%c52183040][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_208732160 = memref.subview %s37[%c208732160][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_54190080 = memref.subview %s36[%c54190080][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_216760320 = memref.subview %s37[%c216760320][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_56197120 = memref.subview %s36[%c56197120][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_224788480 = memref.subview %s37[%c224788480][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    %sv_s36_58204160 = memref.subview %s36[%c58204160][2007040][1] : memref<60211200xf32> to memref<2007040xf32, strided<[1], offset: ?>>
    %sv_s37_232816640 = memref.subview %s37[%c232816640][8028160][1] : memref<240844800xf32> to memref<8028160xf32, strided<[1], offset: ?>>
    func.call @conv_weight_replicate(%s0, %ws_conv_wrep_96000_s0, %c96000) {kcert.stage = "s0_archived_conv_grouped_gemm_0"} : (memref<9600xf32>, memref<96000xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_96000_s0, %s24, %s25, %c1200, %c50176, %c80) {kcert.stage = "s0_archived_conv_grouped_gemm_1"} : (memref<96000xf32>, memref<120422400xf32>, memref<60211200xf32>, index, index, index) -> ()
    func.call @tensor_op(%s14, %s17, %s20, %s23, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s25, %ws_bn_61440_a_s2, %ws_bn_61440_b_s2, %c120) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<60211200xf32>, memref<61440xf32>, memref<61440xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s25, %ws_bn_61440_a_s2, %ws_bn_61440_b_s2, %s28, %s29, %ws_bn_120_var_s2, %s12, %s13, %c120) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<60211200xf32>, memref<61440xf32>, memref<61440xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply(%s25, %s28, %s29, %s1, %s2, %s30, %c60211200) {kcert.stage = "s3_archived_bn_apply"} : (memref<60211200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<60211200xf32>, index) -> ()
    func.call @conv_folds(%s30, %s3, %s31, %c1200) {kcert.stage = "s5_archived_conv_folds"} : (memref<60211200xf32>, memref<1080xf32>, memref<60211200xf32>, index) -> ()
    func.call @bn_partials_shifted(%s31, %ws_bn_61440_a_s6, %ws_bn_61440_b_s6, %c120) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<60211200xf32>, memref<61440xf32>, memref<61440xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s31, %ws_bn_61440_a_s6, %ws_bn_61440_b_s6, %s34, %s35, %ws_bn_120_var_s6, %s15, %s16, %c120) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<60211200xf32>, memref<61440xf32>, memref<61440xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, index) -> ()
    func.call @bn_apply_0(%s31, %s34, %s35, %s4, %s5, %s33, %c60211200) {kcert.stage = "s7_archived_bn_apply"} : (memref<60211200xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<120xf32>, memref<60211200xf32>, index) -> ()
    func.call @tensor_op_0(%s33, %s36, %c60211200) {kcert.stage = "s8_archived_elementwise"} : (memref<60211200xf32>, memref<60211200xf32>, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_0, %sv_s37_0, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_0"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_2007040, %sv_s37_8028160, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_1"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_4014080, %sv_s37_16056320, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_2"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_6021120, %sv_s37_24084480, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_3"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_8028160, %sv_s37_32112640, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_4"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_10035200, %sv_s37_40140800, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_5"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_12042240, %sv_s37_48168960, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_6"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_14049280, %sv_s37_56197120, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_7"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_16056320, %sv_s37_64225280, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_8"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_18063360, %sv_s37_72253440, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_9"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_20070400, %sv_s37_80281600, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_10"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_22077440, %sv_s37_88309760, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_11"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_24084480, %sv_s37_96337920, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_12"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_26091520, %sv_s37_104366080, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_13"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_28098560, %sv_s37_112394240, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_14"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_30105600, %sv_s37_120422400, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_15"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_32112640, %sv_s37_128450560, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_16"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_34119680, %sv_s37_136478720, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_17"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_36126720, %sv_s37_144506880, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_18"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_38133760, %sv_s37_152535040, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_19"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_40140800, %sv_s37_160563200, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_20"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_42147840, %sv_s37_168591360, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_21"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_44154880, %sv_s37_176619520, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_22"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_46161920, %sv_s37_184647680, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_23"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_48168960, %sv_s37_192675840, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_24"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_50176000, %sv_s37_200704000, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_25"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_52183040, %sv_s37_208732160, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_26"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_0, %sv_s36_54190080, %sv_s37_216760320, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_27"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_6400, %sv_s36_56197120, %sv_s37_224788480, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_28"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv_grouped_tf32(%sv_s6_12800, %sv_s36_58204160, %sv_s37_232816640, %c160, %c50176, %c40) {kcert.stage = "s9_archived_conv_grouped_tf32_29"} : (memref<6400xf32, strided<[1], offset: ?>>, memref<2007040xf32, strided<[1], offset: ?>>, memref<8028160xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s37, %ws_bn_122880_a_s10, %ws_bn_122880_b_s10, %c480) {kcert.stage = "s10_archived_bn_stats_0"} : (memref<240844800xf32>, memref<122880xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s37, %ws_bn_122880_a_s10, %ws_bn_122880_b_s10, %s40, %s41, %ws_bn_480_var_s10, %c480) {kcert.stage = "s10_archived_bn_stats_1"} : (memref<240844800xf32>, memref<122880xf32>, memref<122880xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update(%s18, %s19, %s40, %ws_bn_480_var_s10, %c480) {kcert.stage = "s10_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_1(%s37, %s40, %s41, %s7, %s8, %s42, %c240844800) {kcert.stage = "s11_archived_bn_apply"} : (memref<240844800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<240844800xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s9, %s24, %s43, %c4800, %c50176, %c240) {kcert.stage = "s13_archived_conv_1x1_tf32"} : (memref<115200xf32>, memref<120422400xf32>, memref<240844800xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s43, %ws_bn_122880_a_s14, %ws_bn_122880_b_s14, %c480) {kcert.stage = "s14_archived_bn_stats_0"} : (memref<240844800xf32>, memref<122880xf32>, memref<122880xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s43, %ws_bn_122880_a_s14, %ws_bn_122880_b_s14, %s46, %s47, %ws_bn_480_var_s14, %c480) {kcert.stage = "s14_archived_bn_stats_1"} : (memref<240844800xf32>, memref<122880xf32>, memref<122880xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_update(%s21, %s22, %s46, %ws_bn_480_var_s14, %c480) {kcert.stage = "s14_archived_bn_stats_2"} : (memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, index) -> ()
    func.call @bn_apply_2(%s43, %s46, %s47, %s10, %s11, %s42, %c240844800) {kcert.stage = "s15_archived_bn_apply"} : (memref<240844800xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<480xf32>, memref<240844800xf32>, index) -> ()
    return
  }

  func.func @conv_weight_replicate(%input: memref<9600xf32>, %output: memref<96000xf32>, %count: index) {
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

  func.func @conv_grouped_gemm(%a: memref<96000xf32>, %b: memref<120422400xf32>, %c: memref<60211200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 80 : index
    %n = arith.constant 50176 : index
    %rb = arith.constant 40 : index
    %sb = arith.constant 4014080 : index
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
          %bv = memref.load %b[%b_index] : memref<120422400xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<60211200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar0 = arith.constant 1 : i64
    %scalar1 = arith.constant 1 : i64
    %scalar2 = arith.constant 1 : i64
    %scalar3 = arith.constant 1 : i64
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
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<60211200xf32>, %partial: memref<61440xf32>, %partial2: memref<61440xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 6021120 : index
    %chunk = arith.constant 980 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 51 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<60211200xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<60211200xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<61440xf32>
        memref.store %t2, %partial2[%out_index] : memref<61440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<60211200xf32>, %partial: memref<61440xf32>, %partial2: memref<61440xf32>, %save_mean: memref<120xf32>, %save_invstd: memref<120xf32>, %variance: memref<120xf32>, %running_mean: memref<120xf32>, %running_var: memref<120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 512 : index
    %hw = arith.constant 50176 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<60211200xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<61440xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<61440xf32>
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
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<120xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<120xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<120xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<120xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply(%x: memref<60211200xf32>, %save_mean: memref<120xf32>, %save_invstd: memref<120xf32>, %weight: memref<120xf32>, %bias: memref<120xf32>, %y: memref<60211200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 120 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<60211200xf32>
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
      memref.store %tail0, %y[%i] : memref<60211200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds(%input: memref<60211200xf32>, %weight: memref<1080xf32>, %output: memref<60211200xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c120 = arith.constant 120 : index
    %c1 = arith.constant 1 : index
    %c6021120 = arith.constant 6021120 : index
    %c50176 = arith.constant 50176 : index
    %c9 = arith.constant 9 : index
    %c224 = arith.constant 224 : index
    %c3 = arith.constant 3 : index
    %c225 = arith.constant 225 : index
    %c223 = arith.constant 223 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c120 : index
      %channel = arith.remui %r, %c120 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c6021120 : index
      %gbase = arith.muli %group, %c50176 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c50176 : index
      scf.for %p = %zero to %c50176 step %one {
        %oh = arith.divui %p, %c224 : index
        %ow = arith.remui %p, %c224 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c225 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c223 : index
          %ic_h = arith.remui %sh_h, %c224 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c225 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c223 : index
          %ic_w = arith.remui %sh_w, %c224 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c50176 : index
          %rowo = arith.muli %ic_h, %c224 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<60211200xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<1080xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<60211200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_0(%x: memref<60211200xf32>, %save_mean: memref<120xf32>, %save_invstd: memref<120xf32>, %weight: memref<120xf32>, %bias: memref<120xf32>, %y: memref<60211200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 120 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<60211200xf32>
      %mean = memref.load %save_mean[%channel] : memref<120xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<120xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<120xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<120xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<60211200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<60211200xf32>, %buf1: memref<60211200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c10 = arith.constant 10 : index
    %c40 = arith.constant 40 : index
    %c224 = arith.constant 224 : index
    %c50176 = arith.constant 50176 : index
    %c150528 = arith.constant 150528 : index
    %c2007040 = arith.constant 2007040 : index
    %c6021120 = arith.constant 6021120 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c224 : index
      %a0_t4 = arith.muli %a0_c4, %c1 : index
      %a0_q3 = arith.divui %i, %c224 : index
      %a0_c3 = arith.remui %a0_q3, %c224 : index
      %a0_t3 = arith.muli %a0_c3, %c224 : index
      %a0_q2 = arith.divui %i, %c50176 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c2007040 : index
      %a0_q1 = arith.divui %i, %c150528 : index
      %a0_c1 = arith.remui %a0_q1, %c40 : index
      %a0_t1 = arith.muli %a0_c1, %c50176 : index
      %a0_q0 = arith.divui %i, %c6021120 : index
      %a0_c0 = arith.remui %a0_q0, %c10 : index
      %a0_t0 = arith.muli %a0_c0, %c6021120 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<60211200xf32>
      memref.store %x0, %buf1[%i] : memref<60211200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_tf32(%a: memref<6400xf32, strided<[1], offset: ?>>, %b: memref<2007040xf32, strided<[1], offset: ?>>, %c: memref<8028160xf32, strided<[1], offset: ?>>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 40 : index
    %n = arith.constant 50176 : index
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
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<6400xf32, strided<[1], offset: ?>>
          %bv = memref.load %b[%b_index] : memref<2007040xf32, strided<[1], offset: ?>>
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
        memref.store %dot, %c[%c_index] : memref<8028160xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<240844800xf32>, %partial: memref<122880xf32>, %partial2: memref<122880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 24084480 : index
    %chunk = arith.constant 1960 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<240844800xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<240844800xf32>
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

  func.func @bn_reduce_shifted_0(%x: memref<240844800xf32>, %partial: memref<122880xf32>, %partial2: memref<122880xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %variance: memref<480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 50176 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<240844800xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<480xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<480xf32>
        memref.store %var, %variance[%slot_index] : memref<480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<480xf32>, %running_var: memref<480xf32>, %save_mean: memref<480xf32>, %variance: memref<480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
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

  func.func @bn_apply_1(%x: memref<240844800xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<240844800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 480 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<240844800xf32>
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
      memref.store %tail0, %y[%i] : memref<240844800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched(%a: memref<115200xf32>, %b: memref<120422400xf32>, %c: memref<240844800xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 240 : index
    %n = arith.constant 50176 : index
    %rb = arith.constant 480 : index
    %sb = arith.constant 12042240 : index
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
          %av = memref.load %a[%a_index] : memref<115200xf32>
          %bv = memref.load %b[%b_index] : memref<120422400xf32>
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
        memref.store %dot, %c[%c_index] : memref<240844800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_2(%x: memref<240844800xf32>, %save_mean: memref<480xf32>, %save_invstd: memref<480xf32>, %weight: memref<480xf32>, %bias: memref<480xf32>, %y: memref<240844800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 480 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<240844800xf32>
      %mean = memref.load %save_mean[%channel] : memref<480xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<480xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<480xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<480xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<240844800xf32>
      %tail0 = arith.addf %other0, %affine : f32
      memref.store %tail0, %y[%i] : memref<240844800xf32>
    } {kcert.id = "elem"}
    return
  }
}
