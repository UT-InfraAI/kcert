module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s50: memref<655360xf32>, %s0: memref<131072xf32>, %s4: memref<131072xf32>, %s2: memref<1024xf32>, %s6: memref<1024xf32>, %s1: memref<262144xf32>, %s5: memref<262144xf32>, %s3: memref<1024xf32>, %s7: memref<1024xf32>, %s51: memref<30720xf32>, %s52: memref<30720xf32>, %s6199: memref<2621440xf32>, %s8: memref<524288xf32>, %s12: memref<524288xf32>, %s10: memref<1024xf32>, %s14: memref<1024xf32>, %s9: memref<262144xf32>, %s13: memref<262144xf32>, %s11: memref<1024xf32>, %s15: memref<1024xf32>, %s12346: memref<2621440xf32>, %s16: memref<524288xf32>, %s20: memref<524288xf32>, %s18: memref<1024xf32>, %s22: memref<1024xf32>, %s17: memref<262144xf32>, %s21: memref<262144xf32>, %s19: memref<1024xf32>, %s23: memref<1024xf32>, %s18493: memref<2621440xf32>, %s24: memref<524288xf32>, %s28: memref<524288xf32>, %s26: memref<1024xf32>, %s30: memref<1024xf32>, %s25: memref<262144xf32>, %s29: memref<262144xf32>, %s27: memref<1024xf32>, %s31: memref<1024xf32>, %s24640: memref<2621440xf32>, %s32: memref<524288xf32>, %s36: memref<524288xf32>, %s34: memref<1024xf32>, %s38: memref<1024xf32>, %s33: memref<262144xf32>, %s37: memref<262144xf32>, %s35: memref<1024xf32>, %s39: memref<1024xf32>, %s30787: memref<2621440xf32>, %s40: memref<524288xf32>, %s44: memref<524288xf32>, %s42: memref<1024xf32>, %s46: memref<1024xf32>, %s41: memref<262144xf32>, %s45: memref<262144xf32>, %s43: memref<1024xf32>, %s47: memref<1024xf32>, %s36934: memref<2621440xf32>, %s48: memref<5120xf32>, %s36937: memref<100xf32>, %s49: memref<10xf32>) {
    %c655360 = arith.constant 655360 : index
    %c262144 = arith.constant 262144 : index
    %c2048 = arith.constant 2048 : index
    %c5120 = arith.constant 5120 : index
    %c128 = arith.constant 128 : index
    %c524288 = arith.constant 524288 : index
    %c0 = arith.constant 0 : index
    %c2560 = arith.constant 2560 : index
    %c1048576 = arith.constant 1048576 : index
    %c512 = arith.constant 512 : index
    %c10240 = arith.constant 10240 : index
    %c15360 = arith.constant 15360 : index
    %c20480 = arith.constant 20480 : index
    %c25600 = arith.constant 25600 : index
    %c30720 = arith.constant 30720 : index
    %c2616320 = arith.constant 2616320 : index
    %c20 = arith.constant 20 : index
    %c10 = arith.constant 10 : index
    %c256 = arith.constant 256 : index
    %ws_prnn0_xa_s0 = memref.alloc() : memref<655360xf32>
    %ws_prnn0_wih_s0 = memref.alloc() : memref<262144xf32>
    %ws_prnn0_bih_s0 = memref.alloc() : memref<2048xf32>
    %ws_prnn0_gx_s0 = memref.alloc() : memref<10485760xf32>
    %ws_prnn0_w_s0 = memref.alloc() : memref<524288xf32>
    %ws_prnn0_b_s0 = memref.alloc() : memref<2048xf32>
    %ws_prnn0_h0_s0 = memref.alloc() : memref<5120xf32>
    %ws_prnn0_c0_s0 = memref.alloc() : memref<5120xf32>
    %ws_prnn0_cn_s0 = memref.alloc() : memref<5120xf32>
    %ws_prnn0_hn_s0 = memref.alloc() : memref<5120xf32>
    %s3124 = memref.alloc() : memref<2560xf32>
    %s6197 = memref.alloc() : memref<2560xf32>
    %s3121 = memref.alloc() : memref<2560xf32>
    %s6194 = memref.alloc() : memref<2560xf32>
    %ws_prnn7173_wih_s7173 = memref.alloc() : memref<1048576xf32>
    %ws_prnn7173_bih_s7173 = memref.alloc() : memref<2048xf32>
    %ws_prnn7173_gx_s7173 = memref.alloc() : memref<10485760xf32>
    %ws_prnn7173_w_s7173 = memref.alloc() : memref<524288xf32>
    %ws_prnn7173_b_s7173 = memref.alloc() : memref<2048xf32>
    %ws_prnn7173_h0_s7173 = memref.alloc() : memref<5120xf32>
    %ws_prnn7173_c0_s7173 = memref.alloc() : memref<5120xf32>
    %ws_prnn7173_cn_s7173 = memref.alloc() : memref<5120xf32>
    %ws_prnn7173_hn_s7173 = memref.alloc() : memref<5120xf32>
    %s9271 = memref.alloc() : memref<2560xf32>
    %s12344 = memref.alloc() : memref<2560xf32>
    %s9268 = memref.alloc() : memref<2560xf32>
    %s12341 = memref.alloc() : memref<2560xf32>
    %ws_prnn14346_wih_s14346 = memref.alloc() : memref<1048576xf32>
    %ws_prnn14346_bih_s14346 = memref.alloc() : memref<2048xf32>
    %ws_prnn14346_gx_s14346 = memref.alloc() : memref<10485760xf32>
    %ws_prnn14346_w_s14346 = memref.alloc() : memref<524288xf32>
    %ws_prnn14346_b_s14346 = memref.alloc() : memref<2048xf32>
    %ws_prnn14346_h0_s14346 = memref.alloc() : memref<5120xf32>
    %ws_prnn14346_c0_s14346 = memref.alloc() : memref<5120xf32>
    %ws_prnn14346_cn_s14346 = memref.alloc() : memref<5120xf32>
    %ws_prnn14346_hn_s14346 = memref.alloc() : memref<5120xf32>
    %s15418 = memref.alloc() : memref<2560xf32>
    %s18491 = memref.alloc() : memref<2560xf32>
    %s15415 = memref.alloc() : memref<2560xf32>
    %s18488 = memref.alloc() : memref<2560xf32>
    %ws_prnn21519_wih_s21519 = memref.alloc() : memref<1048576xf32>
    %ws_prnn21519_bih_s21519 = memref.alloc() : memref<2048xf32>
    %ws_prnn21519_gx_s21519 = memref.alloc() : memref<10485760xf32>
    %ws_prnn21519_w_s21519 = memref.alloc() : memref<524288xf32>
    %ws_prnn21519_b_s21519 = memref.alloc() : memref<2048xf32>
    %ws_prnn21519_h0_s21519 = memref.alloc() : memref<5120xf32>
    %ws_prnn21519_c0_s21519 = memref.alloc() : memref<5120xf32>
    %ws_prnn21519_cn_s21519 = memref.alloc() : memref<5120xf32>
    %ws_prnn21519_hn_s21519 = memref.alloc() : memref<5120xf32>
    %s21565 = memref.alloc() : memref<2560xf32>
    %s24638 = memref.alloc() : memref<2560xf32>
    %s21562 = memref.alloc() : memref<2560xf32>
    %s24635 = memref.alloc() : memref<2560xf32>
    %ws_prnn28692_wih_s28692 = memref.alloc() : memref<1048576xf32>
    %ws_prnn28692_bih_s28692 = memref.alloc() : memref<2048xf32>
    %ws_prnn28692_gx_s28692 = memref.alloc() : memref<10485760xf32>
    %ws_prnn28692_w_s28692 = memref.alloc() : memref<524288xf32>
    %ws_prnn28692_b_s28692 = memref.alloc() : memref<2048xf32>
    %ws_prnn28692_h0_s28692 = memref.alloc() : memref<5120xf32>
    %ws_prnn28692_c0_s28692 = memref.alloc() : memref<5120xf32>
    %ws_prnn28692_cn_s28692 = memref.alloc() : memref<5120xf32>
    %ws_prnn28692_hn_s28692 = memref.alloc() : memref<5120xf32>
    %s27712 = memref.alloc() : memref<2560xf32>
    %s30785 = memref.alloc() : memref<2560xf32>
    %s27709 = memref.alloc() : memref<2560xf32>
    %s30782 = memref.alloc() : memref<2560xf32>
    %ws_prnn35865_wih_s35865 = memref.alloc() : memref<1048576xf32>
    %ws_prnn35865_bih_s35865 = memref.alloc() : memref<2048xf32>
    %ws_prnn35865_gx_s35865 = memref.alloc() : memref<10485760xf32>
    %ws_prnn35865_w_s35865 = memref.alloc() : memref<524288xf32>
    %ws_prnn35865_b_s35865 = memref.alloc() : memref<2048xf32>
    %ws_prnn35865_h0_s35865 = memref.alloc() : memref<5120xf32>
    %ws_prnn35865_c0_s35865 = memref.alloc() : memref<5120xf32>
    %ws_prnn35865_cn_s35865 = memref.alloc() : memref<5120xf32>
    %ws_prnn35865_hn_s35865 = memref.alloc() : memref<5120xf32>
    %s33859 = memref.alloc() : memref<2560xf32>
    %s36932 = memref.alloc() : memref<2560xf32>
    %s33856 = memref.alloc() : memref<2560xf32>
    %s36929 = memref.alloc() : memref<2560xf32>
    %s36935 = memref.alloc() : memref<30720xf32>
    %s36936 = memref.alloc() : memref<30720xf32>
    %ws_s36937_200_s43040 = memref.alloc() : memref<200xf32>
    %sv_s51_0 = memref.subview %s51[%c0][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_s52_0 = memref.subview %s52[%c0][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn0_hn_s0_0 = memref.subview %ws_prnn0_hn_s0[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn0_hn_s0_2560 = memref.subview %ws_prnn0_hn_s0[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn0_cn_s0_0 = memref.subview %ws_prnn0_cn_s0[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn0_cn_s0_2560 = memref.subview %ws_prnn0_cn_s0[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s51_5120 = memref.subview %s51[%c5120][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_s52_5120 = memref.subview %s52[%c5120][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn7173_hn_s7173_0 = memref.subview %ws_prnn7173_hn_s7173[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn7173_hn_s7173_2560 = memref.subview %ws_prnn7173_hn_s7173[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn7173_cn_s7173_0 = memref.subview %ws_prnn7173_cn_s7173[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn7173_cn_s7173_2560 = memref.subview %ws_prnn7173_cn_s7173[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s51_10240 = memref.subview %s51[%c10240][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_s52_10240 = memref.subview %s52[%c10240][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn14346_hn_s14346_0 = memref.subview %ws_prnn14346_hn_s14346[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn14346_hn_s14346_2560 = memref.subview %ws_prnn14346_hn_s14346[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn14346_cn_s14346_0 = memref.subview %ws_prnn14346_cn_s14346[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn14346_cn_s14346_2560 = memref.subview %ws_prnn14346_cn_s14346[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s51_15360 = memref.subview %s51[%c15360][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_s52_15360 = memref.subview %s52[%c15360][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn21519_hn_s21519_0 = memref.subview %ws_prnn21519_hn_s21519[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn21519_hn_s21519_2560 = memref.subview %ws_prnn21519_hn_s21519[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn21519_cn_s21519_0 = memref.subview %ws_prnn21519_cn_s21519[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn21519_cn_s21519_2560 = memref.subview %ws_prnn21519_cn_s21519[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s51_20480 = memref.subview %s51[%c20480][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_s52_20480 = memref.subview %s52[%c20480][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn28692_hn_s28692_0 = memref.subview %ws_prnn28692_hn_s28692[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn28692_hn_s28692_2560 = memref.subview %ws_prnn28692_hn_s28692[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn28692_cn_s28692_0 = memref.subview %ws_prnn28692_cn_s28692[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn28692_cn_s28692_2560 = memref.subview %ws_prnn28692_cn_s28692[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s51_25600 = memref.subview %s51[%c25600][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_s52_25600 = memref.subview %s52[%c25600][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn35865_hn_s35865_0 = memref.subview %ws_prnn35865_hn_s35865[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn35865_hn_s35865_2560 = memref.subview %ws_prnn35865_hn_s35865[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn35865_cn_s35865_0 = memref.subview %ws_prnn35865_cn_s35865[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn35865_cn_s35865_2560 = memref.subview %ws_prnn35865_cn_s35865[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s36934_2616320 = memref.subview %s36934[%c2616320][5120][1] : memref<2621440xf32> to memref<5120xf32, strided<[1], offset: ?>>
    func.call @tensor_op(%s50, %ws_prnn0_xa_s0, %c655360) {kcert.stage = "s0_persistent_lstm_0"} : (memref<655360xf32>, memref<655360xf32>, index) -> ()
    func.call @cat(%s0, %s4, %ws_prnn0_wih_s0, %c262144) {kcert.stage = "s0_persistent_lstm_1"} : (memref<131072xf32>, memref<131072xf32>, memref<262144xf32>, index) -> ()
    func.call @cat_0(%s2, %s6, %ws_prnn0_bih_s0, %c2048) {kcert.stage = "s0_persistent_lstm_2"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm(%ws_prnn0_xa_s0, %ws_prnn0_wih_s0, %ws_prnn0_gx_s0, %ws_prnn0_bih_s0, %c5120, %c2048, %c128) {kcert.stage = "s0_persistent_lstm_3"} : (memref<655360xf32>, memref<262144xf32>, memref<10485760xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @cat_1(%s1, %s5, %ws_prnn0_w_s0, %c524288) {kcert.stage = "s0_persistent_lstm_4"} : (memref<262144xf32>, memref<262144xf32>, memref<524288xf32>, index) -> ()
    func.call @cat_0(%s3, %s7, %ws_prnn0_b_s0, %c2048) {kcert.stage = "s0_persistent_lstm_5"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s51_0, %ws_prnn0_h0_s0, %c5120) {kcert.stage = "s0_persistent_lstm_6"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s52_0, %ws_prnn0_c0_s0, %c5120) {kcert.stage = "s0_persistent_lstm_7"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn0_w_s0, %ws_prnn0_b_s0, %ws_prnn0_gx_s0, %ws_prnn0_h0_s0, %ws_prnn0_c0_s0, %s6199, %ws_prnn0_cn_s0, %ws_prnn0_hn_s0) {kcert.stage = "s0_persistent_lstm_8"} : (memref<524288xf32>, memref<2048xf32>, memref<10485760xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_1(%sv_ws_prnn0_hn_s0_0, %s3124, %c2560) {kcert.stage = "s0_persistent_lstm_9"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn0_hn_s0_2560, %s6197, %c2560) {kcert.stage = "s0_persistent_lstm_10"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn0_cn_s0_0, %s3121, %c2560) {kcert.stage = "s0_persistent_lstm_11"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn0_cn_s0_2560, %s6194, %c2560) {kcert.stage = "s0_persistent_lstm_12"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s8, %s12, %ws_prnn7173_wih_s7173, %c1048576) {kcert.stage = "s7173_persistent_lstm_0"} : (memref<524288xf32>, memref<524288xf32>, memref<1048576xf32>, index) -> ()
    func.call @cat_0(%s10, %s14, %ws_prnn7173_bih_s7173, %c2048) {kcert.stage = "s7173_persistent_lstm_1"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm_0(%s6199, %ws_prnn7173_wih_s7173, %ws_prnn7173_gx_s7173, %ws_prnn7173_bih_s7173, %c5120, %c2048, %c512) {kcert.stage = "s7173_persistent_lstm_2"} : (memref<2621440xf32>, memref<1048576xf32>, memref<10485760xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @cat_1(%s9, %s13, %ws_prnn7173_w_s7173, %c524288) {kcert.stage = "s7173_persistent_lstm_3"} : (memref<262144xf32>, memref<262144xf32>, memref<524288xf32>, index) -> ()
    func.call @cat_0(%s11, %s15, %ws_prnn7173_b_s7173, %c2048) {kcert.stage = "s7173_persistent_lstm_4"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s51_5120, %ws_prnn7173_h0_s7173, %c5120) {kcert.stage = "s7173_persistent_lstm_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s52_5120, %ws_prnn7173_c0_s7173, %c5120) {kcert.stage = "s7173_persistent_lstm_6"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn7173_w_s7173, %ws_prnn7173_b_s7173, %ws_prnn7173_gx_s7173, %ws_prnn7173_h0_s7173, %ws_prnn7173_c0_s7173, %s12346, %ws_prnn7173_cn_s7173, %ws_prnn7173_hn_s7173) {kcert.stage = "s7173_persistent_lstm_7"} : (memref<524288xf32>, memref<2048xf32>, memref<10485760xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_1(%sv_ws_prnn7173_hn_s7173_0, %s9271, %c2560) {kcert.stage = "s7173_persistent_lstm_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn7173_hn_s7173_2560, %s12344, %c2560) {kcert.stage = "s7173_persistent_lstm_9"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn7173_cn_s7173_0, %s9268, %c2560) {kcert.stage = "s7173_persistent_lstm_10"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn7173_cn_s7173_2560, %s12341, %c2560) {kcert.stage = "s7173_persistent_lstm_11"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s16, %s20, %ws_prnn14346_wih_s14346, %c1048576) {kcert.stage = "s14346_persistent_lstm_0"} : (memref<524288xf32>, memref<524288xf32>, memref<1048576xf32>, index) -> ()
    func.call @cat_0(%s18, %s22, %ws_prnn14346_bih_s14346, %c2048) {kcert.stage = "s14346_persistent_lstm_1"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm_0(%s12346, %ws_prnn14346_wih_s14346, %ws_prnn14346_gx_s14346, %ws_prnn14346_bih_s14346, %c5120, %c2048, %c512) {kcert.stage = "s14346_persistent_lstm_2"} : (memref<2621440xf32>, memref<1048576xf32>, memref<10485760xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @cat_1(%s17, %s21, %ws_prnn14346_w_s14346, %c524288) {kcert.stage = "s14346_persistent_lstm_3"} : (memref<262144xf32>, memref<262144xf32>, memref<524288xf32>, index) -> ()
    func.call @cat_0(%s19, %s23, %ws_prnn14346_b_s14346, %c2048) {kcert.stage = "s14346_persistent_lstm_4"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s51_10240, %ws_prnn14346_h0_s14346, %c5120) {kcert.stage = "s14346_persistent_lstm_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s52_10240, %ws_prnn14346_c0_s14346, %c5120) {kcert.stage = "s14346_persistent_lstm_6"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn14346_w_s14346, %ws_prnn14346_b_s14346, %ws_prnn14346_gx_s14346, %ws_prnn14346_h0_s14346, %ws_prnn14346_c0_s14346, %s18493, %ws_prnn14346_cn_s14346, %ws_prnn14346_hn_s14346) {kcert.stage = "s14346_persistent_lstm_7"} : (memref<524288xf32>, memref<2048xf32>, memref<10485760xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_1(%sv_ws_prnn14346_hn_s14346_0, %s15418, %c2560) {kcert.stage = "s14346_persistent_lstm_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn14346_hn_s14346_2560, %s18491, %c2560) {kcert.stage = "s14346_persistent_lstm_9"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn14346_cn_s14346_0, %s15415, %c2560) {kcert.stage = "s14346_persistent_lstm_10"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn14346_cn_s14346_2560, %s18488, %c2560) {kcert.stage = "s14346_persistent_lstm_11"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s24, %s28, %ws_prnn21519_wih_s21519, %c1048576) {kcert.stage = "s21519_persistent_lstm_0"} : (memref<524288xf32>, memref<524288xf32>, memref<1048576xf32>, index) -> ()
    func.call @cat_0(%s26, %s30, %ws_prnn21519_bih_s21519, %c2048) {kcert.stage = "s21519_persistent_lstm_1"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm_0(%s18493, %ws_prnn21519_wih_s21519, %ws_prnn21519_gx_s21519, %ws_prnn21519_bih_s21519, %c5120, %c2048, %c512) {kcert.stage = "s21519_persistent_lstm_2"} : (memref<2621440xf32>, memref<1048576xf32>, memref<10485760xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @cat_1(%s25, %s29, %ws_prnn21519_w_s21519, %c524288) {kcert.stage = "s21519_persistent_lstm_3"} : (memref<262144xf32>, memref<262144xf32>, memref<524288xf32>, index) -> ()
    func.call @cat_0(%s27, %s31, %ws_prnn21519_b_s21519, %c2048) {kcert.stage = "s21519_persistent_lstm_4"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s51_15360, %ws_prnn21519_h0_s21519, %c5120) {kcert.stage = "s21519_persistent_lstm_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s52_15360, %ws_prnn21519_c0_s21519, %c5120) {kcert.stage = "s21519_persistent_lstm_6"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn21519_w_s21519, %ws_prnn21519_b_s21519, %ws_prnn21519_gx_s21519, %ws_prnn21519_h0_s21519, %ws_prnn21519_c0_s21519, %s24640, %ws_prnn21519_cn_s21519, %ws_prnn21519_hn_s21519) {kcert.stage = "s21519_persistent_lstm_7"} : (memref<524288xf32>, memref<2048xf32>, memref<10485760xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_1(%sv_ws_prnn21519_hn_s21519_0, %s21565, %c2560) {kcert.stage = "s21519_persistent_lstm_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn21519_hn_s21519_2560, %s24638, %c2560) {kcert.stage = "s21519_persistent_lstm_9"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn21519_cn_s21519_0, %s21562, %c2560) {kcert.stage = "s21519_persistent_lstm_10"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn21519_cn_s21519_2560, %s24635, %c2560) {kcert.stage = "s21519_persistent_lstm_11"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s32, %s36, %ws_prnn28692_wih_s28692, %c1048576) {kcert.stage = "s28692_persistent_lstm_0"} : (memref<524288xf32>, memref<524288xf32>, memref<1048576xf32>, index) -> ()
    func.call @cat_0(%s34, %s38, %ws_prnn28692_bih_s28692, %c2048) {kcert.stage = "s28692_persistent_lstm_1"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm_0(%s24640, %ws_prnn28692_wih_s28692, %ws_prnn28692_gx_s28692, %ws_prnn28692_bih_s28692, %c5120, %c2048, %c512) {kcert.stage = "s28692_persistent_lstm_2"} : (memref<2621440xf32>, memref<1048576xf32>, memref<10485760xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @cat_1(%s33, %s37, %ws_prnn28692_w_s28692, %c524288) {kcert.stage = "s28692_persistent_lstm_3"} : (memref<262144xf32>, memref<262144xf32>, memref<524288xf32>, index) -> ()
    func.call @cat_0(%s35, %s39, %ws_prnn28692_b_s28692, %c2048) {kcert.stage = "s28692_persistent_lstm_4"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s51_20480, %ws_prnn28692_h0_s28692, %c5120) {kcert.stage = "s28692_persistent_lstm_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s52_20480, %ws_prnn28692_c0_s28692, %c5120) {kcert.stage = "s28692_persistent_lstm_6"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn28692_w_s28692, %ws_prnn28692_b_s28692, %ws_prnn28692_gx_s28692, %ws_prnn28692_h0_s28692, %ws_prnn28692_c0_s28692, %s30787, %ws_prnn28692_cn_s28692, %ws_prnn28692_hn_s28692) {kcert.stage = "s28692_persistent_lstm_7"} : (memref<524288xf32>, memref<2048xf32>, memref<10485760xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_1(%sv_ws_prnn28692_hn_s28692_0, %s27712, %c2560) {kcert.stage = "s28692_persistent_lstm_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn28692_hn_s28692_2560, %s30785, %c2560) {kcert.stage = "s28692_persistent_lstm_9"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn28692_cn_s28692_0, %s27709, %c2560) {kcert.stage = "s28692_persistent_lstm_10"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn28692_cn_s28692_2560, %s30782, %c2560) {kcert.stage = "s28692_persistent_lstm_11"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s40, %s44, %ws_prnn35865_wih_s35865, %c1048576) {kcert.stage = "s35865_persistent_lstm_0"} : (memref<524288xf32>, memref<524288xf32>, memref<1048576xf32>, index) -> ()
    func.call @cat_0(%s42, %s46, %ws_prnn35865_bih_s35865, %c2048) {kcert.stage = "s35865_persistent_lstm_1"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm_0(%s30787, %ws_prnn35865_wih_s35865, %ws_prnn35865_gx_s35865, %ws_prnn35865_bih_s35865, %c5120, %c2048, %c512) {kcert.stage = "s35865_persistent_lstm_2"} : (memref<2621440xf32>, memref<1048576xf32>, memref<10485760xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @cat_1(%s41, %s45, %ws_prnn35865_w_s35865, %c524288) {kcert.stage = "s35865_persistent_lstm_3"} : (memref<262144xf32>, memref<262144xf32>, memref<524288xf32>, index) -> ()
    func.call @cat_0(%s43, %s47, %ws_prnn35865_b_s35865, %c2048) {kcert.stage = "s35865_persistent_lstm_4"} : (memref<1024xf32>, memref<1024xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s51_25600, %ws_prnn35865_h0_s35865, %c5120) {kcert.stage = "s35865_persistent_lstm_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s52_25600, %ws_prnn35865_c0_s35865, %c5120) {kcert.stage = "s35865_persistent_lstm_6"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn35865_w_s35865, %ws_prnn35865_b_s35865, %ws_prnn35865_gx_s35865, %ws_prnn35865_h0_s35865, %ws_prnn35865_c0_s35865, %s36934, %ws_prnn35865_cn_s35865, %ws_prnn35865_hn_s35865) {kcert.stage = "s35865_persistent_lstm_7"} : (memref<524288xf32>, memref<2048xf32>, memref<10485760xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_1(%sv_ws_prnn35865_hn_s35865_0, %s33859, %c2560) {kcert.stage = "s35865_persistent_lstm_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn35865_hn_s35865_2560, %s36932, %c2560) {kcert.stage = "s35865_persistent_lstm_9"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn35865_cn_s35865_0, %s33856, %c2560) {kcert.stage = "s35865_persistent_lstm_10"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_ws_prnn35865_cn_s35865_2560, %s36929, %c2560) {kcert.stage = "s35865_persistent_lstm_11"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_3(%s3121, %s6194, %s9268, %s12341, %s15415, %s18488, %s21562, %s24635, %s27709, %s30782, %s33856, %s36929, %s36935, %c30720) {kcert.stage = "s43038_stack"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<30720xf32>, index) -> ()
    func.call @cat_3(%s3124, %s6197, %s9271, %s12344, %s15418, %s18491, %s21565, %s24638, %s27712, %s30785, %s33859, %s36932, %s36936, %c30720) {kcert.stage = "s43039_stack"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<30720xf32>, index) -> ()
    func.call @split_partials(%sv_s36934_2616320, %s48, %ws_s36937_200_s43040, %c20, %c10, %c256) {kcert.stage = "s43040_addmm_0"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, memref<200xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s36937_200_s43040, %s36937, %s49, %c10) {kcert.stage = "s43040_addmm_1"} : (memref<200xf32>, memref<100xf32>, memref<10xf32>, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<655360xf32>, %buf1: memref<655360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c1280 = arith.constant 1280 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c128 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c10 : index
      %a0_t1 = arith.muli %a0_c1, %c65536 : index
      %a0_q0 = arith.divui %i, %c1280 : index
      %a0_c0 = arith.remui %a0_q0, %c512 : index
      %a0_t0 = arith.muli %a0_c0, %c128 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<655360xf32>
      memref.store %x0, %buf1[%i] : memref<655360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<131072xf32>, %in_1: memref<131072xf32>, %output: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c262144 = arith.constant 262144 : index
    %c128 = arith.constant 128 : index
    %c2048 = arith.constant 2048 : index
    %c1024 = arith.constant 1024 : index
    %c131072 = arith.constant 131072 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c262144 : index
      %cr = arith.divui %i, %c128 : index
      %c = arith.remui %cr, %c2048 : index
      %r = arith.remui %i, %c128 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1024 : index
      %cb0 = arith.muli %lc0, %c128 : index
      %qb0 = arith.muli %q, %c131072 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<131072xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1024 : index
      %cb1 = arith.muli %lc1, %c128 : index
      %qb1 = arith.muli %q, %c131072 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<131072xf32>
      %lt0 = arith.cmpi ult, %c, %c1024 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_0(%in_0: memref<1024xf32>, %in_1: memref<1024xf32>, %output: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2048 = arith.constant 2048 : index
    %c1 = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2048 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c2048 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1024 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c1024 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<1024xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1024 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c1024 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<1024xf32>
      %lt0 = arith.cmpi ult, %c, %c1024 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<655360xf32>, %b: memref<262144xf32>, %c: memref<10485760xf32>, %bias: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 2048 : index
    %pb = arith.constant 128 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<655360xf32>
          %bv = memref.load %b[%b_index] : memref<262144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<2048xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<10485760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_1(%in_0: memref<262144xf32>, %in_1: memref<262144xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c524288 = arith.constant 524288 : index
    %c256 = arith.constant 256 : index
    %c2048 = arith.constant 2048 : index
    %c1024 = arith.constant 1024 : index
    %c262144 = arith.constant 262144 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c524288 : index
      %cr = arith.divui %i, %c256 : index
      %c = arith.remui %cr, %c2048 : index
      %r = arith.remui %i, %c256 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1024 : index
      %cb0 = arith.muli %lc0, %c256 : index
      %qb0 = arith.muli %q, %c262144 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<262144xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1024 : index
      %cb1 = arith.muli %lc1, %c256 : index
      %qb1 = arith.muli %q, %c262144 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<262144xf32>
      %lt0 = arith.cmpi ult, %c, %c1024 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<5120xf32, strided<[1], offset: ?>>, %buf1: memref<5120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<5120xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<5120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @rnn(%w: memref<524288xf32>, %bias: memref<2048xf32>, %gx: memref<10485760xf32>, %h0: memref<5120xf32>, %c0: memref<5120xf32>, %out: memref<2621440xf32>, %cn: memref<5120xf32>, %hn: memref<5120xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %ks = arith.constant 128 : index
    %slices = arith.constant 2 : index
    %batch = arith.constant 10 : index
    %hidden = arith.constant 256 : index
    %rows = arith.constant 1024 : index
    %dirs = arith.constant 2 : index
    %last = arith.constant 511 : index
    %steps = arith.constant 512 : index
    %cells = arith.constant 5120 : index
    %off0 = arith.constant 0 : index
    %off1 = arith.constant 256 : index
    %off2 = arith.constant 512 : index
    %off3 = arith.constant 768 : index
    %fzero = arith.constant 0.0 : f32
    scf.for %g = %zero to %steps step %one {
      scf.for %e = %zero to %cells step %one {
        %cj = arith.remui %e, %hidden : index
        %cr = arith.divui %e, %hidden : index
        %cb = arith.remui %cr, %batch : index
        %cd = arith.divui %cr, %batch : index
        %crv = arith.subi %last, %g : index
        %cz = arith.cmpi eq, %cd, %zero : index
        %ct = arith.select %cz, %g, %crv : index
        %gl = arith.addi %g, %last : index
        %gm = arith.remui %gl, %steps : index
        %pv = arith.subi %last, %gm : index
        %tp = arith.select %cz, %gm, %pv : index
        %first = arith.cmpi eq, %g, %zero : index
        %co1 = arith.muli %ct, %batch : index
        %co2 = arith.addi %co1, %cb : index
        %co3 = arith.muli %co2, %dirs : index
        %co4 = arith.addi %co3, %cd : index
        %co5 = arith.muli %co4, %hidden : index
        %coi = arith.addi %co5, %cj : index
        %cgxb = arith.muli %co4, %rows : index
        %cdn = arith.muli %cd, %rows : index
        %sb1 = arith.muli %cd, %batch : index
        %sb2 = arith.addi %sb1, %cb : index
        %sbase = arith.muli %sb2, %hidden : index
        %p1 = arith.muli %tp, %batch : index
        %p2 = arith.addi %p1, %cb : index
        %p3 = arith.muli %p2, %dirs : index
        %p4 = arith.addi %p3, %cd : index
        %pbase = arith.muli %p4, %hidden : index
        %gate0_hj = arith.addi %off0, %cj : index
        %gate0_m = arith.addi %cdn, %gate0_hj : index
        %gate0_wrow = arith.muli %gate0_m, %hidden : index
        %gate0_total = scf.for %gate0_q = %zero to %slices step %one iter_args(%gate0_acc = %fzero) -> (f32) {
          %gate0_qk = arith.muli %gate0_q, %ks : index
          %gate0_wb = arith.addi %gate0_wrow, %gate0_qk : index
          %gate0_s0 = arith.addi %sbase, %gate0_qk : index
          %gate0_s1 = arith.addi %pbase, %gate0_qk : index
          %gate0_dot = scf.for %gate0_k = %zero to %ks step %one iter_args(%gate0_a = %fzero) -> (f32) {
            %gate0_wi = arith.addi %gate0_wb, %gate0_k : index
            %gate0_i0 = arith.addi %gate0_s0, %gate0_k : index
            %gate0_i1 = arith.addi %gate0_s1, %gate0_k : index
            %gate0_wv = memref.load %w[%gate0_wi] : memref<524288xf32>
            %gate0_hv = scf.if %first -> (f32) {
              %gate0_hva = memref.load %h0[%gate0_i0] : memref<5120xf32>
              scf.yield %gate0_hva : f32
            } else {
              %gate0_hvb = memref.load %out[%gate0_i1] : memref<2621440xf32>
              scf.yield %gate0_hvb : f32
            }
            %gate0_next = math.fma %gate0_wv, %gate0_hv, %gate0_a : f32
            scf.yield %gate0_next : f32
          } {kcert.id = "loop0.0.0.0"}
          %gate0_nacc = arith.addf %gate0_acc, %gate0_dot : f32
          scf.yield %gate0_nacc : f32
        } {kcert.id = "loop0.0.0"}
        %gate0_bv = memref.load %bias[%gate0_m] : memref<2048xf32>
        %gate0_gh = arith.addf %gate0_total, %gate0_bv : f32
        %gate0_gxi = arith.addi %cgxb, %gate0_hj : index
        %gate0_gx = memref.load %gx[%gate0_gxi] : memref<10485760xf32>
        %gate1_hj = arith.addi %off1, %cj : index
        %gate1_m = arith.addi %cdn, %gate1_hj : index
        %gate1_wrow = arith.muli %gate1_m, %hidden : index
        %gate1_total = scf.for %gate1_q = %zero to %slices step %one iter_args(%gate1_acc = %fzero) -> (f32) {
          %gate1_qk = arith.muli %gate1_q, %ks : index
          %gate1_wb = arith.addi %gate1_wrow, %gate1_qk : index
          %gate1_s0 = arith.addi %sbase, %gate1_qk : index
          %gate1_s1 = arith.addi %pbase, %gate1_qk : index
          %gate1_dot = scf.for %gate1_k = %zero to %ks step %one iter_args(%gate1_a = %fzero) -> (f32) {
            %gate1_wi = arith.addi %gate1_wb, %gate1_k : index
            %gate1_i0 = arith.addi %gate1_s0, %gate1_k : index
            %gate1_i1 = arith.addi %gate1_s1, %gate1_k : index
            %gate1_wv = memref.load %w[%gate1_wi] : memref<524288xf32>
            %gate1_hv = scf.if %first -> (f32) {
              %gate1_hva = memref.load %h0[%gate1_i0] : memref<5120xf32>
              scf.yield %gate1_hva : f32
            } else {
              %gate1_hvb = memref.load %out[%gate1_i1] : memref<2621440xf32>
              scf.yield %gate1_hvb : f32
            }
            %gate1_next = math.fma %gate1_wv, %gate1_hv, %gate1_a : f32
            scf.yield %gate1_next : f32
          } {kcert.id = "loop0.0.1.0"}
          %gate1_nacc = arith.addf %gate1_acc, %gate1_dot : f32
          scf.yield %gate1_nacc : f32
        } {kcert.id = "loop0.0.1"}
        %gate1_bv = memref.load %bias[%gate1_m] : memref<2048xf32>
        %gate1_gh = arith.addf %gate1_total, %gate1_bv : f32
        %gate1_gxi = arith.addi %cgxb, %gate1_hj : index
        %gate1_gx = memref.load %gx[%gate1_gxi] : memref<10485760xf32>
        %gate2_hj = arith.addi %off2, %cj : index
        %gate2_m = arith.addi %cdn, %gate2_hj : index
        %gate2_wrow = arith.muli %gate2_m, %hidden : index
        %gate2_total = scf.for %gate2_q = %zero to %slices step %one iter_args(%gate2_acc = %fzero) -> (f32) {
          %gate2_qk = arith.muli %gate2_q, %ks : index
          %gate2_wb = arith.addi %gate2_wrow, %gate2_qk : index
          %gate2_s0 = arith.addi %sbase, %gate2_qk : index
          %gate2_s1 = arith.addi %pbase, %gate2_qk : index
          %gate2_dot = scf.for %gate2_k = %zero to %ks step %one iter_args(%gate2_a = %fzero) -> (f32) {
            %gate2_wi = arith.addi %gate2_wb, %gate2_k : index
            %gate2_i0 = arith.addi %gate2_s0, %gate2_k : index
            %gate2_i1 = arith.addi %gate2_s1, %gate2_k : index
            %gate2_wv = memref.load %w[%gate2_wi] : memref<524288xf32>
            %gate2_hv = scf.if %first -> (f32) {
              %gate2_hva = memref.load %h0[%gate2_i0] : memref<5120xf32>
              scf.yield %gate2_hva : f32
            } else {
              %gate2_hvb = memref.load %out[%gate2_i1] : memref<2621440xf32>
              scf.yield %gate2_hvb : f32
            }
            %gate2_next = math.fma %gate2_wv, %gate2_hv, %gate2_a : f32
            scf.yield %gate2_next : f32
          } {kcert.id = "loop0.0.2.0"}
          %gate2_nacc = arith.addf %gate2_acc, %gate2_dot : f32
          scf.yield %gate2_nacc : f32
        } {kcert.id = "loop0.0.2"}
        %gate2_bv = memref.load %bias[%gate2_m] : memref<2048xf32>
        %gate2_gh = arith.addf %gate2_total, %gate2_bv : f32
        %gate2_gxi = arith.addi %cgxb, %gate2_hj : index
        %gate2_gx = memref.load %gx[%gate2_gxi] : memref<10485760xf32>
        %gate3_hj = arith.addi %off3, %cj : index
        %gate3_m = arith.addi %cdn, %gate3_hj : index
        %gate3_wrow = arith.muli %gate3_m, %hidden : index
        %gate3_total = scf.for %gate3_q = %zero to %slices step %one iter_args(%gate3_acc = %fzero) -> (f32) {
          %gate3_qk = arith.muli %gate3_q, %ks : index
          %gate3_wb = arith.addi %gate3_wrow, %gate3_qk : index
          %gate3_s0 = arith.addi %sbase, %gate3_qk : index
          %gate3_s1 = arith.addi %pbase, %gate3_qk : index
          %gate3_dot = scf.for %gate3_k = %zero to %ks step %one iter_args(%gate3_a = %fzero) -> (f32) {
            %gate3_wi = arith.addi %gate3_wb, %gate3_k : index
            %gate3_i0 = arith.addi %gate3_s0, %gate3_k : index
            %gate3_i1 = arith.addi %gate3_s1, %gate3_k : index
            %gate3_wv = memref.load %w[%gate3_wi] : memref<524288xf32>
            %gate3_hv = scf.if %first -> (f32) {
              %gate3_hva = memref.load %h0[%gate3_i0] : memref<5120xf32>
              scf.yield %gate3_hva : f32
            } else {
              %gate3_hvb = memref.load %out[%gate3_i1] : memref<2621440xf32>
              scf.yield %gate3_hvb : f32
            }
            %gate3_next = math.fma %gate3_wv, %gate3_hv, %gate3_a : f32
            scf.yield %gate3_next : f32
          } {kcert.id = "loop0.0.3.0"}
          %gate3_nacc = arith.addf %gate3_acc, %gate3_dot : f32
          scf.yield %gate3_nacc : f32
        } {kcert.id = "loop0.0.3"}
        %gate3_bv = memref.load %bias[%gate3_m] : memref<2048xf32>
        %gate3_gh = arith.addf %gate3_total, %gate3_bv : f32
        %gate3_gxi = arith.addi %cgxb, %gate3_hj : index
        %gate3_gx = memref.load %gx[%gate3_gxi] : memref<10485760xf32>
        %cold = scf.if %first -> (f32) {
          %colda = memref.load %c0[%e] : memref<5120xf32>
          scf.yield %colda : f32
        } else {
          %coldb = memref.load %cn[%e] : memref<5120xf32>
          scf.yield %coldb : f32
        }
        %gate0_pre = arith.addf %gate0_gh, %gate0_gx : f32
        %gate0_f0 = arith.constant 0x00000000 : f32
        %gate0_f1 = arith.constant 0x3F800000 : f32
        %gate0_fm1 = arith.constant 0xBF800000 : f32
        %gate0_s_n = arith.cmpf ogt, %gate0_f0, %gate0_pre : f32
        %gate0_s_m = arith.mulf %gate0_pre, %gate0_fm1 : f32
        %gate0_s_t = arith.select %gate0_s_n, %gate0_pre, %gate0_s_m : f32
        %gate0_s_e = math.exp %gate0_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate0_s_d = arith.addf %gate0_f1, %gate0_s_e : f32
        %gate0_s_u = arith.select %gate0_s_n, %gate0_s_e, %gate0_f1 : f32
        %gate0_r = arith.divf %gate0_s_u, %gate0_s_d : f32
        memref.store %gate0_r, %out[%coi] : memref<2621440xf32>
        %gate1_pre = arith.addf %gate1_gh, %gate1_gx : f32
        %gate1_f0 = arith.constant 0x00000000 : f32
        %gate1_f1 = arith.constant 0x3F800000 : f32
        %gate1_fm1 = arith.constant 0xBF800000 : f32
        %gate1_s_n = arith.cmpf ogt, %gate1_f0, %gate1_pre : f32
        %gate1_s_m = arith.mulf %gate1_pre, %gate1_fm1 : f32
        %gate1_s_t = arith.select %gate1_s_n, %gate1_pre, %gate1_s_m : f32
        %gate1_s_e = math.exp %gate1_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate1_s_d = arith.addf %gate1_f1, %gate1_s_e : f32
        %gate1_s_u = arith.select %gate1_s_n, %gate1_s_e, %gate1_f1 : f32
        %gate1_r = arith.divf %gate1_s_u, %gate1_s_d : f32
        memref.store %gate1_r, %out[%coi] : memref<2621440xf32>
        %gate2_pre = arith.addf %gate2_gh, %gate2_gx : f32
        %gate2_f0 = arith.constant 0x00000000 : f32
        %gate2_f1 = arith.constant 0x3F800000 : f32
        %gate2_f2 = arith.constant 0x40000000 : f32
        %gate2_fm2 = arith.constant 0xC0000000 : f32
        %gate2_fm1 = arith.constant 0xBF800000 : f32
        %gate2_t_n = arith.cmpf ogt, %gate2_f0, %gate2_pre : f32
        %gate2_t_d = arith.mulf %gate2_pre, %gate2_f2 : f32
        %gate2_t_m = arith.mulf %gate2_pre, %gate2_fm2 : f32
        %gate2_t_t = arith.select %gate2_t_n, %gate2_t_d, %gate2_t_m : f32
        %gate2_t_e = math.exp %gate2_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate2_t_a = arith.subf %gate2_f1, %gate2_t_e : f32
        %gate2_t_b = arith.addf %gate2_f1, %gate2_t_e : f32
        %gate2_t_q = arith.divf %gate2_t_a, %gate2_t_b : f32
        %gate2_t_f = arith.mulf %gate2_t_q, %gate2_fm1 : f32
        %gate2_r = arith.select %gate2_t_n, %gate2_t_f, %gate2_t_q : f32
        memref.store %gate2_r, %out[%coi] : memref<2621440xf32>
        %gate3_pre = arith.addf %gate3_gh, %gate3_gx : f32
        %gate3_f0 = arith.constant 0x00000000 : f32
        %gate3_f1 = arith.constant 0x3F800000 : f32
        %gate3_fm1 = arith.constant 0xBF800000 : f32
        %gate3_s_n = arith.cmpf ogt, %gate3_f0, %gate3_pre : f32
        %gate3_s_m = arith.mulf %gate3_pre, %gate3_fm1 : f32
        %gate3_s_t = arith.select %gate3_s_n, %gate3_pre, %gate3_s_m : f32
        %gate3_s_e = math.exp %gate3_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate3_s_d = arith.addf %gate3_f1, %gate3_s_e : f32
        %gate3_s_u = arith.select %gate3_s_n, %gate3_s_e, %gate3_f1 : f32
        %gate3_r = arith.divf %gate3_s_u, %gate3_s_d : f32
        memref.store %gate3_r, %out[%coi] : memref<2621440xf32>
        %fc = arith.mulf %gate1_r, %cold : f32
        %iu = arith.mulf %gate0_r, %gate2_r : f32
        %cnew = arith.addf %fc, %iu : f32
        %cell_f0 = arith.constant 0x00000000 : f32
        %cell_f1 = arith.constant 0x3F800000 : f32
        %cell_f2 = arith.constant 0x40000000 : f32
        %cell_fm2 = arith.constant 0xC0000000 : f32
        %cell_fm1 = arith.constant 0xBF800000 : f32
        %cell_t_n = arith.cmpf ogt, %cell_f0, %cnew : f32
        %cell_t_d = arith.mulf %cnew, %cell_f2 : f32
        %cell_t_m = arith.mulf %cnew, %cell_fm2 : f32
        %cell_t_t = arith.select %cell_t_n, %cell_t_d, %cell_t_m : f32
        %cell_t_e = math.exp %cell_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %cell_t_a = arith.subf %cell_f1, %cell_t_e : f32
        %cell_t_b = arith.addf %cell_f1, %cell_t_e : f32
        %cell_t_q = arith.divf %cell_t_a, %cell_t_b : f32
        %cell_t_f = arith.mulf %cell_t_q, %cell_fm1 : f32
        %cell_r = arith.select %cell_t_n, %cell_t_f, %cell_t_q : f32
        %hnew = arith.mulf %gate3_r, %cell_r : f32
        memref.store %hnew, %out[%coi] : memref<2621440xf32>
        memref.store %cnew, %cn[%e] : memref<5120xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    scf.for %he = %zero to %cells step %one {
      %hj = arith.remui %he, %hidden : index
      %hr = arith.divui %he, %hidden : index
      %hb = arith.remui %hr, %batch : index
      %hd = arith.divui %hr, %batch : index
      %hz = arith.cmpi eq, %hd, %zero : index
      %ht = arith.select %hz, %last, %zero : index
      %h1 = arith.muli %ht, %batch : index
      %h2 = arith.addi %h1, %hb : index
      %h3 = arith.muli %h2, %dirs : index
      %h4 = arith.addi %h3, %hd : index
      %h5 = arith.muli %h4, %hidden : index
      %hi = arith.addi %h5, %hj : index
      %hv = memref.load %out[%hi] : memref<2621440xf32>
      memref.store %hv, %hn[%he] : memref<5120xf32>
    } {kcert.id = "loop1"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<2560xf32, strided<[1], offset: ?>>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_2(%in_0: memref<524288xf32>, %in_1: memref<524288xf32>, %output: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1048576 = arith.constant 1048576 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c1024 = arith.constant 1024 : index
    %c524288 = arith.constant 524288 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1048576 : index
      %cr = arith.divui %i, %c512 : index
      %c = arith.remui %cr, %c2048 : index
      %r = arith.remui %i, %c512 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1024 : index
      %cb0 = arith.muli %lc0, %c512 : index
      %qb0 = arith.muli %q, %c524288 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<524288xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1024 : index
      %cb1 = arith.muli %lc1, %c512 : index
      %qb1 = arith.muli %q, %c524288 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<524288xf32>
      %lt0 = arith.cmpi ult, %c, %c1024 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm_0(%a: memref<2621440xf32>, %b: memref<1048576xf32>, %c: memref<10485760xf32>, %bias: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 2048 : index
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
          %av = memref.load %a[%a_index] : memref<2621440xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<2048xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<10485760xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_3(%in_0: memref<2560xf32>, %in_1: memref<2560xf32>, %in_2: memref<2560xf32>, %in_3: memref<2560xf32>, %in_4: memref<2560xf32>, %in_5: memref<2560xf32>, %in_6: memref<2560xf32>, %in_7: memref<2560xf32>, %in_8: memref<2560xf32>, %in_9: memref<2560xf32>, %in_10: memref<2560xf32>, %in_11: memref<2560xf32>, %output: memref<30720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c30720 = arith.constant 30720 : index
    %c2560 = arith.constant 2560 : index
    %c12 = arith.constant 12 : index
    %c1 = arith.constant 1 : index
    %c11 = arith.constant 11 : index
    %c10 = arith.constant 10 : index
    %c9 = arith.constant 9 : index
    %c8 = arith.constant 8 : index
    %c7 = arith.constant 7 : index
    %c6 = arith.constant 6 : index
    %c5 = arith.constant 5 : index
    %c4 = arith.constant 4 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c30720 : index
      %cr = arith.divui %i, %c2560 : index
      %c = arith.remui %cr, %c12 : index
      %r = arith.remui %i, %c2560 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1 : index
      %cb0 = arith.muli %lc0, %c2560 : index
      %qb0 = arith.muli %q, %c2560 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<2560xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1 : index
      %cb1 = arith.muli %lc1, %c2560 : index
      %qb1 = arith.muli %q, %c2560 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<2560xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c1 : index
      %cb2 = arith.muli %lc2, %c2560 : index
      %qb2 = arith.muli %q, %c2560 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<2560xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c1 : index
      %cb3 = arith.muli %lc3, %c2560 : index
      %qb3 = arith.muli %q, %c2560 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<2560xf32>
      %sh4 = arith.addi %c, %zero : index
      %lc4 = arith.remui %sh4, %c1 : index
      %cb4 = arith.muli %lc4, %c2560 : index
      %qb4 = arith.muli %q, %c2560 : index
      %ab4 = arith.addi %qb4, %cb4 : index
      %ad4 = arith.addi %ab4, %r : index
      %x4 = memref.load %in_4[%ad4] : memref<2560xf32>
      %sh5 = arith.addi %c, %zero : index
      %lc5 = arith.remui %sh5, %c1 : index
      %cb5 = arith.muli %lc5, %c2560 : index
      %qb5 = arith.muli %q, %c2560 : index
      %ab5 = arith.addi %qb5, %cb5 : index
      %ad5 = arith.addi %ab5, %r : index
      %x5 = memref.load %in_5[%ad5] : memref<2560xf32>
      %sh6 = arith.addi %c, %zero : index
      %lc6 = arith.remui %sh6, %c1 : index
      %cb6 = arith.muli %lc6, %c2560 : index
      %qb6 = arith.muli %q, %c2560 : index
      %ab6 = arith.addi %qb6, %cb6 : index
      %ad6 = arith.addi %ab6, %r : index
      %x6 = memref.load %in_6[%ad6] : memref<2560xf32>
      %sh7 = arith.addi %c, %zero : index
      %lc7 = arith.remui %sh7, %c1 : index
      %cb7 = arith.muli %lc7, %c2560 : index
      %qb7 = arith.muli %q, %c2560 : index
      %ab7 = arith.addi %qb7, %cb7 : index
      %ad7 = arith.addi %ab7, %r : index
      %x7 = memref.load %in_7[%ad7] : memref<2560xf32>
      %sh8 = arith.addi %c, %zero : index
      %lc8 = arith.remui %sh8, %c1 : index
      %cb8 = arith.muli %lc8, %c2560 : index
      %qb8 = arith.muli %q, %c2560 : index
      %ab8 = arith.addi %qb8, %cb8 : index
      %ad8 = arith.addi %ab8, %r : index
      %x8 = memref.load %in_8[%ad8] : memref<2560xf32>
      %sh9 = arith.addi %c, %zero : index
      %lc9 = arith.remui %sh9, %c1 : index
      %cb9 = arith.muli %lc9, %c2560 : index
      %qb9 = arith.muli %q, %c2560 : index
      %ab9 = arith.addi %qb9, %cb9 : index
      %ad9 = arith.addi %ab9, %r : index
      %x9 = memref.load %in_9[%ad9] : memref<2560xf32>
      %sh10 = arith.addi %c, %zero : index
      %lc10 = arith.remui %sh10, %c1 : index
      %cb10 = arith.muli %lc10, %c2560 : index
      %qb10 = arith.muli %q, %c2560 : index
      %ab10 = arith.addi %qb10, %cb10 : index
      %ad10 = arith.addi %ab10, %r : index
      %x10 = memref.load %in_10[%ad10] : memref<2560xf32>
      %sh11 = arith.addi %c, %zero : index
      %lc11 = arith.remui %sh11, %c1 : index
      %cb11 = arith.muli %lc11, %c2560 : index
      %qb11 = arith.muli %q, %c2560 : index
      %ab11 = arith.addi %qb11, %cb11 : index
      %ad11 = arith.addi %ab11, %r : index
      %x11 = memref.load %in_11[%ad11] : memref<2560xf32>
      %lt10 = arith.cmpi ult, %c, %c11 : index
      %v10 = arith.select %lt10, %x10, %x11 : f32
      %lt9 = arith.cmpi ult, %c, %c10 : index
      %v9 = arith.select %lt9, %x9, %v10 : f32
      %lt8 = arith.cmpi ult, %c, %c9 : index
      %v8 = arith.select %lt8, %x8, %v9 : f32
      %lt7 = arith.cmpi ult, %c, %c8 : index
      %v7 = arith.select %lt7, %x7, %v8 : f32
      %lt6 = arith.cmpi ult, %c, %c7 : index
      %v6 = arith.select %lt6, %x6, %v7 : f32
      %lt5 = arith.cmpi ult, %c, %c6 : index
      %v5 = arith.select %lt5, %x5, %v6 : f32
      %lt4 = arith.cmpi ult, %c, %c5 : index
      %v4 = arith.select %lt4, %x4, %v5 : f32
      %lt3 = arith.cmpi ult, %c, %c4 : index
      %v3 = arith.select %lt3, %x3, %v4 : f32
      %lt2 = arith.cmpi ult, %c, %c3 : index
      %v2 = arith.select %lt2, %x2, %v3 : f32
      %lt1 = arith.cmpi ult, %c, %c2 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c1 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<30720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<5120xf32, strided<[1], offset: ?>>, %b: memref<5120xf32>, %c: memref<200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 10 : index
    %pb = arith.constant 512 : index
    %rb = arith.constant 10 : index
    %sb = arith.constant 256 : index
    %sa = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<5120xf32, strided<[1], offset: ?>>
          %bv = memref.load %b[%b_index] : memref<5120xf32>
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
        memref.store %dot, %c[%c_index] : memref<200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<200xf32>, %out: memref<100xf32>, %bias: memref<10xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 10 : index
    %slice_pitch = arith.constant 100 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<200xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<10xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<100xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
