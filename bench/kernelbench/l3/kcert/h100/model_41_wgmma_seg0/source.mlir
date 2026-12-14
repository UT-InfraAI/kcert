module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s0: memref<98304xf32>, %s4: memref<98304xf32>, %s2: memref<768xf32>, %s6: memref<768xf32>, %s49: memref<655360xf32>, %s1: memref<196608xf32>, %s5: memref<196608xf32>, %s3: memref<768xf32>, %s7: memref<768xf32>, %s50: memref<30720xf32>, %s4149: memref<2621440xf32>, %s8: memref<393216xf32>, %s12: memref<393216xf32>, %s10: memref<768xf32>, %s14: memref<768xf32>, %s9: memref<196608xf32>, %s13: memref<196608xf32>, %s11: memref<768xf32>, %s15: memref<768xf32>, %s8248: memref<2621440xf32>, %s16: memref<393216xf32>, %s20: memref<393216xf32>, %s18: memref<768xf32>, %s22: memref<768xf32>, %s17: memref<196608xf32>, %s21: memref<196608xf32>, %s19: memref<768xf32>, %s23: memref<768xf32>, %s12347: memref<2621440xf32>, %s24: memref<393216xf32>, %s28: memref<393216xf32>, %s26: memref<768xf32>, %s30: memref<768xf32>, %s25: memref<196608xf32>, %s29: memref<196608xf32>, %s27: memref<768xf32>, %s31: memref<768xf32>, %s16446: memref<2621440xf32>, %s32: memref<393216xf32>, %s36: memref<393216xf32>, %s34: memref<768xf32>, %s38: memref<768xf32>, %s33: memref<196608xf32>, %s37: memref<196608xf32>, %s35: memref<768xf32>, %s39: memref<768xf32>, %s20545: memref<2621440xf32>, %s40: memref<393216xf32>, %s44: memref<393216xf32>, %s42: memref<768xf32>, %s46: memref<768xf32>, %s41: memref<196608xf32>, %s45: memref<196608xf32>, %s43: memref<768xf32>, %s47: memref<768xf32>, %s24644: memref<2621440xf32>) {
    %c196608 = arith.constant 196608 : index
    %c1536 = arith.constant 1536 : index
    %c5120 = arith.constant 5120 : index
    %c128 = arith.constant 128 : index
    %c393216 = arith.constant 393216 : index
    %c0 = arith.constant 0 : index
    %c2560 = arith.constant 2560 : index
    %c786432 = arith.constant 786432 : index
    %c512 = arith.constant 512 : index
    %c10240 = arith.constant 10240 : index
    %c15360 = arith.constant 15360 : index
    %c20480 = arith.constant 20480 : index
    %c25600 = arith.constant 25600 : index
    %c30720 = arith.constant 30720 : index
    %ws_prnn0_wih_s0 = memref.alloc() : memref<196608xf32>
    %ws_prnn0_bih_s0 = memref.alloc() : memref<1536xf32>
    %ws_prnn0_gx_s0 = memref.alloc() : memref<7864320xf32>
    %ws_prnn0_w_s0 = memref.alloc() : memref<393216xf32>
    %ws_prnn0_b_s0 = memref.alloc() : memref<1536xf32>
    %ws_prnn0_h0_s0 = memref.alloc() : memref<5120xf32>
    %ws_prnn0_c0u_s0 = memref.alloc() : memref<5120xf32>
    %ws_prnn0_cnu_s0 = memref.alloc() : memref<5120xf32>
    %ws_prnn0_hn_s0 = memref.alloc() : memref<5120xf32>
    %s2098 = memref.alloc() : memref<2560xf32>
    %s4147 = memref.alloc() : memref<2560xf32>
    %ws_prnn8197_wih_s8197 = memref.alloc() : memref<786432xf32>
    %ws_prnn8197_bih_s8197 = memref.alloc() : memref<1536xf32>
    %ws_prnn8197_gx_s8197 = memref.alloc() : memref<7864320xf32>
    %ws_prnn8197_w_s8197 = memref.alloc() : memref<393216xf32>
    %ws_prnn8197_b_s8197 = memref.alloc() : memref<1536xf32>
    %ws_prnn8197_h0_s8197 = memref.alloc() : memref<5120xf32>
    %ws_prnn8197_c0u_s8197 = memref.alloc() : memref<5120xf32>
    %ws_prnn8197_cnu_s8197 = memref.alloc() : memref<5120xf32>
    %ws_prnn8197_hn_s8197 = memref.alloc() : memref<5120xf32>
    %s6197 = memref.alloc() : memref<2560xf32>
    %s8246 = memref.alloc() : memref<2560xf32>
    %ws_prnn16394_wih_s16394 = memref.alloc() : memref<786432xf32>
    %ws_prnn16394_bih_s16394 = memref.alloc() : memref<1536xf32>
    %ws_prnn16394_gx_s16394 = memref.alloc() : memref<7864320xf32>
    %ws_prnn16394_w_s16394 = memref.alloc() : memref<393216xf32>
    %ws_prnn16394_b_s16394 = memref.alloc() : memref<1536xf32>
    %ws_prnn16394_h0_s16394 = memref.alloc() : memref<5120xf32>
    %ws_prnn16394_c0u_s16394 = memref.alloc() : memref<5120xf32>
    %ws_prnn16394_cnu_s16394 = memref.alloc() : memref<5120xf32>
    %ws_prnn16394_hn_s16394 = memref.alloc() : memref<5120xf32>
    %s10296 = memref.alloc() : memref<2560xf32>
    %s12345 = memref.alloc() : memref<2560xf32>
    %ws_prnn24591_wih_s24591 = memref.alloc() : memref<786432xf32>
    %ws_prnn24591_bih_s24591 = memref.alloc() : memref<1536xf32>
    %ws_prnn24591_gx_s24591 = memref.alloc() : memref<7864320xf32>
    %ws_prnn24591_w_s24591 = memref.alloc() : memref<393216xf32>
    %ws_prnn24591_b_s24591 = memref.alloc() : memref<1536xf32>
    %ws_prnn24591_h0_s24591 = memref.alloc() : memref<5120xf32>
    %ws_prnn24591_c0u_s24591 = memref.alloc() : memref<5120xf32>
    %ws_prnn24591_cnu_s24591 = memref.alloc() : memref<5120xf32>
    %ws_prnn24591_hn_s24591 = memref.alloc() : memref<5120xf32>
    %s14395 = memref.alloc() : memref<2560xf32>
    %s16444 = memref.alloc() : memref<2560xf32>
    %ws_prnn32788_wih_s32788 = memref.alloc() : memref<786432xf32>
    %ws_prnn32788_bih_s32788 = memref.alloc() : memref<1536xf32>
    %ws_prnn32788_gx_s32788 = memref.alloc() : memref<7864320xf32>
    %ws_prnn32788_w_s32788 = memref.alloc() : memref<393216xf32>
    %ws_prnn32788_b_s32788 = memref.alloc() : memref<1536xf32>
    %ws_prnn32788_h0_s32788 = memref.alloc() : memref<5120xf32>
    %ws_prnn32788_c0u_s32788 = memref.alloc() : memref<5120xf32>
    %ws_prnn32788_cnu_s32788 = memref.alloc() : memref<5120xf32>
    %ws_prnn32788_hn_s32788 = memref.alloc() : memref<5120xf32>
    %s18494 = memref.alloc() : memref<2560xf32>
    %s20543 = memref.alloc() : memref<2560xf32>
    %ws_prnn40985_wih_s40985 = memref.alloc() : memref<786432xf32>
    %ws_prnn40985_bih_s40985 = memref.alloc() : memref<1536xf32>
    %ws_prnn40985_gx_s40985 = memref.alloc() : memref<7864320xf32>
    %ws_prnn40985_w_s40985 = memref.alloc() : memref<393216xf32>
    %ws_prnn40985_b_s40985 = memref.alloc() : memref<1536xf32>
    %ws_prnn40985_h0_s40985 = memref.alloc() : memref<5120xf32>
    %ws_prnn40985_c0u_s40985 = memref.alloc() : memref<5120xf32>
    %ws_prnn40985_cnu_s40985 = memref.alloc() : memref<5120xf32>
    %ws_prnn40985_hn_s40985 = memref.alloc() : memref<5120xf32>
    %s22593 = memref.alloc() : memref<2560xf32>
    %s24642 = memref.alloc() : memref<2560xf32>
    %s24645 = memref.alloc() : memref<30720xf32>
    %sv_s50_0 = memref.subview %s50[%c0][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn0_hn_s0_0 = memref.subview %ws_prnn0_hn_s0[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn0_hn_s0_2560 = memref.subview %ws_prnn0_hn_s0[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s50_5120 = memref.subview %s50[%c5120][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn8197_hn_s8197_0 = memref.subview %ws_prnn8197_hn_s8197[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn8197_hn_s8197_2560 = memref.subview %ws_prnn8197_hn_s8197[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s50_10240 = memref.subview %s50[%c10240][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn16394_hn_s16394_0 = memref.subview %ws_prnn16394_hn_s16394[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn16394_hn_s16394_2560 = memref.subview %ws_prnn16394_hn_s16394[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s50_15360 = memref.subview %s50[%c15360][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn24591_hn_s24591_0 = memref.subview %ws_prnn24591_hn_s24591[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn24591_hn_s24591_2560 = memref.subview %ws_prnn24591_hn_s24591[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s50_20480 = memref.subview %s50[%c20480][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn32788_hn_s32788_0 = memref.subview %ws_prnn32788_hn_s32788[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn32788_hn_s32788_2560 = memref.subview %ws_prnn32788_hn_s32788[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s50_25600 = memref.subview %s50[%c25600][5120][1] : memref<30720xf32> to memref<5120xf32, strided<[1], offset: ?>>
    %sv_ws_prnn40985_hn_s40985_0 = memref.subview %ws_prnn40985_hn_s40985[%c0][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_ws_prnn40985_hn_s40985_2560 = memref.subview %ws_prnn40985_hn_s40985[%c2560][2560][1] : memref<5120xf32> to memref<2560xf32, strided<[1], offset: ?>>
    func.call @cat(%s0, %s4, %ws_prnn0_wih_s0, %c196608) {kcert.stage = "s0_persistent_gru_0"} : (memref<98304xf32>, memref<98304xf32>, memref<196608xf32>, index) -> ()
    func.call @cat_0(%s2, %s6, %ws_prnn0_bih_s0, %c1536) {kcert.stage = "s0_persistent_gru_1"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @l3_addmm(%s49, %ws_prnn0_wih_s0, %ws_prnn0_gx_s0, %ws_prnn0_bih_s0, %c5120, %c1536, %c128) {kcert.stage = "s0_persistent_gru_2"} : (memref<655360xf32>, memref<196608xf32>, memref<7864320xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @cat_1(%s1, %s5, %ws_prnn0_w_s0, %c393216) {kcert.stage = "s0_persistent_gru_3"} : (memref<196608xf32>, memref<196608xf32>, memref<393216xf32>, index) -> ()
    func.call @cat_0(%s3, %s7, %ws_prnn0_b_s0, %c1536) {kcert.stage = "s0_persistent_gru_4"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @tensor_op(%sv_s50_0, %ws_prnn0_h0_s0, %c5120) {kcert.stage = "s0_persistent_gru_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn0_w_s0, %ws_prnn0_b_s0, %ws_prnn0_gx_s0, %ws_prnn0_h0_s0, %ws_prnn0_c0u_s0, %s4149, %ws_prnn0_cnu_s0, %ws_prnn0_hn_s0) {kcert.stage = "s0_persistent_gru_6"} : (memref<393216xf32>, memref<1536xf32>, memref<7864320xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_0(%sv_ws_prnn0_hn_s0_0, %s2098, %c2560) {kcert.stage = "s0_persistent_gru_7"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_0(%sv_ws_prnn0_hn_s0_2560, %s4147, %c2560) {kcert.stage = "s0_persistent_gru_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s8, %s12, %ws_prnn8197_wih_s8197, %c786432) {kcert.stage = "s8197_persistent_gru_0"} : (memref<393216xf32>, memref<393216xf32>, memref<786432xf32>, index) -> ()
    func.call @cat_0(%s10, %s14, %ws_prnn8197_bih_s8197, %c1536) {kcert.stage = "s8197_persistent_gru_1"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @l3_addmm_0(%s4149, %ws_prnn8197_wih_s8197, %ws_prnn8197_gx_s8197, %ws_prnn8197_bih_s8197, %c5120, %c1536, %c512) {kcert.stage = "s8197_persistent_gru_2"} : (memref<2621440xf32>, memref<786432xf32>, memref<7864320xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @cat_1(%s9, %s13, %ws_prnn8197_w_s8197, %c393216) {kcert.stage = "s8197_persistent_gru_3"} : (memref<196608xf32>, memref<196608xf32>, memref<393216xf32>, index) -> ()
    func.call @cat_0(%s11, %s15, %ws_prnn8197_b_s8197, %c1536) {kcert.stage = "s8197_persistent_gru_4"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @tensor_op(%sv_s50_5120, %ws_prnn8197_h0_s8197, %c5120) {kcert.stage = "s8197_persistent_gru_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn8197_w_s8197, %ws_prnn8197_b_s8197, %ws_prnn8197_gx_s8197, %ws_prnn8197_h0_s8197, %ws_prnn8197_c0u_s8197, %s8248, %ws_prnn8197_cnu_s8197, %ws_prnn8197_hn_s8197) {kcert.stage = "s8197_persistent_gru_6"} : (memref<393216xf32>, memref<1536xf32>, memref<7864320xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_0(%sv_ws_prnn8197_hn_s8197_0, %s6197, %c2560) {kcert.stage = "s8197_persistent_gru_7"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_0(%sv_ws_prnn8197_hn_s8197_2560, %s8246, %c2560) {kcert.stage = "s8197_persistent_gru_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s16, %s20, %ws_prnn16394_wih_s16394, %c786432) {kcert.stage = "s16394_persistent_gru_0"} : (memref<393216xf32>, memref<393216xf32>, memref<786432xf32>, index) -> ()
    func.call @cat_0(%s18, %s22, %ws_prnn16394_bih_s16394, %c1536) {kcert.stage = "s16394_persistent_gru_1"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @l3_addmm_0(%s8248, %ws_prnn16394_wih_s16394, %ws_prnn16394_gx_s16394, %ws_prnn16394_bih_s16394, %c5120, %c1536, %c512) {kcert.stage = "s16394_persistent_gru_2"} : (memref<2621440xf32>, memref<786432xf32>, memref<7864320xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @cat_1(%s17, %s21, %ws_prnn16394_w_s16394, %c393216) {kcert.stage = "s16394_persistent_gru_3"} : (memref<196608xf32>, memref<196608xf32>, memref<393216xf32>, index) -> ()
    func.call @cat_0(%s19, %s23, %ws_prnn16394_b_s16394, %c1536) {kcert.stage = "s16394_persistent_gru_4"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @tensor_op(%sv_s50_10240, %ws_prnn16394_h0_s16394, %c5120) {kcert.stage = "s16394_persistent_gru_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn16394_w_s16394, %ws_prnn16394_b_s16394, %ws_prnn16394_gx_s16394, %ws_prnn16394_h0_s16394, %ws_prnn16394_c0u_s16394, %s12347, %ws_prnn16394_cnu_s16394, %ws_prnn16394_hn_s16394) {kcert.stage = "s16394_persistent_gru_6"} : (memref<393216xf32>, memref<1536xf32>, memref<7864320xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_0(%sv_ws_prnn16394_hn_s16394_0, %s10296, %c2560) {kcert.stage = "s16394_persistent_gru_7"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_0(%sv_ws_prnn16394_hn_s16394_2560, %s12345, %c2560) {kcert.stage = "s16394_persistent_gru_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s24, %s28, %ws_prnn24591_wih_s24591, %c786432) {kcert.stage = "s24591_persistent_gru_0"} : (memref<393216xf32>, memref<393216xf32>, memref<786432xf32>, index) -> ()
    func.call @cat_0(%s26, %s30, %ws_prnn24591_bih_s24591, %c1536) {kcert.stage = "s24591_persistent_gru_1"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @l3_addmm_0(%s12347, %ws_prnn24591_wih_s24591, %ws_prnn24591_gx_s24591, %ws_prnn24591_bih_s24591, %c5120, %c1536, %c512) {kcert.stage = "s24591_persistent_gru_2"} : (memref<2621440xf32>, memref<786432xf32>, memref<7864320xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @cat_1(%s25, %s29, %ws_prnn24591_w_s24591, %c393216) {kcert.stage = "s24591_persistent_gru_3"} : (memref<196608xf32>, memref<196608xf32>, memref<393216xf32>, index) -> ()
    func.call @cat_0(%s27, %s31, %ws_prnn24591_b_s24591, %c1536) {kcert.stage = "s24591_persistent_gru_4"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @tensor_op(%sv_s50_15360, %ws_prnn24591_h0_s24591, %c5120) {kcert.stage = "s24591_persistent_gru_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn24591_w_s24591, %ws_prnn24591_b_s24591, %ws_prnn24591_gx_s24591, %ws_prnn24591_h0_s24591, %ws_prnn24591_c0u_s24591, %s16446, %ws_prnn24591_cnu_s24591, %ws_prnn24591_hn_s24591) {kcert.stage = "s24591_persistent_gru_6"} : (memref<393216xf32>, memref<1536xf32>, memref<7864320xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_0(%sv_ws_prnn24591_hn_s24591_0, %s14395, %c2560) {kcert.stage = "s24591_persistent_gru_7"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_0(%sv_ws_prnn24591_hn_s24591_2560, %s16444, %c2560) {kcert.stage = "s24591_persistent_gru_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s32, %s36, %ws_prnn32788_wih_s32788, %c786432) {kcert.stage = "s32788_persistent_gru_0"} : (memref<393216xf32>, memref<393216xf32>, memref<786432xf32>, index) -> ()
    func.call @cat_0(%s34, %s38, %ws_prnn32788_bih_s32788, %c1536) {kcert.stage = "s32788_persistent_gru_1"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @l3_addmm_0(%s16446, %ws_prnn32788_wih_s32788, %ws_prnn32788_gx_s32788, %ws_prnn32788_bih_s32788, %c5120, %c1536, %c512) {kcert.stage = "s32788_persistent_gru_2"} : (memref<2621440xf32>, memref<786432xf32>, memref<7864320xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @cat_1(%s33, %s37, %ws_prnn32788_w_s32788, %c393216) {kcert.stage = "s32788_persistent_gru_3"} : (memref<196608xf32>, memref<196608xf32>, memref<393216xf32>, index) -> ()
    func.call @cat_0(%s35, %s39, %ws_prnn32788_b_s32788, %c1536) {kcert.stage = "s32788_persistent_gru_4"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @tensor_op(%sv_s50_20480, %ws_prnn32788_h0_s32788, %c5120) {kcert.stage = "s32788_persistent_gru_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn32788_w_s32788, %ws_prnn32788_b_s32788, %ws_prnn32788_gx_s32788, %ws_prnn32788_h0_s32788, %ws_prnn32788_c0u_s32788, %s20545, %ws_prnn32788_cnu_s32788, %ws_prnn32788_hn_s32788) {kcert.stage = "s32788_persistent_gru_6"} : (memref<393216xf32>, memref<1536xf32>, memref<7864320xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_0(%sv_ws_prnn32788_hn_s32788_0, %s18494, %c2560) {kcert.stage = "s32788_persistent_gru_7"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_0(%sv_ws_prnn32788_hn_s32788_2560, %s20543, %c2560) {kcert.stage = "s32788_persistent_gru_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_2(%s40, %s44, %ws_prnn40985_wih_s40985, %c786432) {kcert.stage = "s40985_persistent_gru_0"} : (memref<393216xf32>, memref<393216xf32>, memref<786432xf32>, index) -> ()
    func.call @cat_0(%s42, %s46, %ws_prnn40985_bih_s40985, %c1536) {kcert.stage = "s40985_persistent_gru_1"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @l3_addmm_0(%s20545, %ws_prnn40985_wih_s40985, %ws_prnn40985_gx_s40985, %ws_prnn40985_bih_s40985, %c5120, %c1536, %c512) {kcert.stage = "s40985_persistent_gru_2"} : (memref<2621440xf32>, memref<786432xf32>, memref<7864320xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @cat_1(%s41, %s45, %ws_prnn40985_w_s40985, %c393216) {kcert.stage = "s40985_persistent_gru_3"} : (memref<196608xf32>, memref<196608xf32>, memref<393216xf32>, index) -> ()
    func.call @cat_0(%s43, %s47, %ws_prnn40985_b_s40985, %c1536) {kcert.stage = "s40985_persistent_gru_4"} : (memref<768xf32>, memref<768xf32>, memref<1536xf32>, index) -> ()
    func.call @tensor_op(%sv_s50_25600, %ws_prnn40985_h0_s40985, %c5120) {kcert.stage = "s40985_persistent_gru_5"} : (memref<5120xf32, strided<[1], offset: ?>>, memref<5120xf32>, index) -> ()
    func.call @rnn(%ws_prnn40985_w_s40985, %ws_prnn40985_b_s40985, %ws_prnn40985_gx_s40985, %ws_prnn40985_h0_s40985, %ws_prnn40985_c0u_s40985, %s24644, %ws_prnn40985_cnu_s40985, %ws_prnn40985_hn_s40985) {kcert.stage = "s40985_persistent_gru_6"} : (memref<393216xf32>, memref<1536xf32>, memref<7864320xf32>, memref<5120xf32>, memref<5120xf32>, memref<2621440xf32>, memref<5120xf32>, memref<5120xf32>) -> ()
    func.call @tensor_op_0(%sv_ws_prnn40985_hn_s40985_0, %s22593, %c2560) {kcert.stage = "s40985_persistent_gru_7"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_0(%sv_ws_prnn40985_hn_s40985_2560, %s24642, %c2560) {kcert.stage = "s40985_persistent_gru_8"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @cat_3(%s2098, %s4147, %s6197, %s8246, %s10296, %s12345, %s14395, %s16444, %s18494, %s20543, %s22593, %s24642, %s24645, %c30720) {kcert.stage = "s49182_stack"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<30720xf32>, index) -> ()
    return
  }

  func.func @cat(%in_0: memref<98304xf32>, %in_1: memref<98304xf32>, %output: memref<196608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196608 = arith.constant 196608 : index
    %c128 = arith.constant 128 : index
    %c1536 = arith.constant 1536 : index
    %c768 = arith.constant 768 : index
    %c98304 = arith.constant 98304 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c196608 : index
      %cr = arith.divui %i, %c128 : index
      %c = arith.remui %cr, %c1536 : index
      %r = arith.remui %i, %c128 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c768 : index
      %cb0 = arith.muli %lc0, %c128 : index
      %qb0 = arith.muli %q, %c98304 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<98304xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c768 : index
      %cb1 = arith.muli %lc1, %c128 : index
      %qb1 = arith.muli %q, %c98304 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<98304xf32>
      %lt0 = arith.cmpi ult, %c, %c768 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<196608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_0(%in_0: memref<768xf32>, %in_1: memref<768xf32>, %output: memref<1536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1536 = arith.constant 1536 : index
    %c1 = arith.constant 1 : index
    %c768 = arith.constant 768 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1536 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c1536 : index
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
      %lt0 = arith.cmpi ult, %c, %c768 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<1536xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<655360xf32>, %b: memref<196608xf32>, %c: memref<7864320xf32>, %bias: memref<1536xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 1536 : index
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
          %bv = memref.load %b[%b_index] : memref<196608xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1536xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<7864320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_1(%in_0: memref<196608xf32>, %in_1: memref<196608xf32>, %output: memref<393216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c393216 = arith.constant 393216 : index
    %c256 = arith.constant 256 : index
    %c1536 = arith.constant 1536 : index
    %c768 = arith.constant 768 : index
    %c196608 = arith.constant 196608 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c393216 : index
      %cr = arith.divui %i, %c256 : index
      %c = arith.remui %cr, %c1536 : index
      %r = arith.remui %i, %c256 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c768 : index
      %cb0 = arith.muli %lc0, %c256 : index
      %qb0 = arith.muli %q, %c196608 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<196608xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c768 : index
      %cb1 = arith.muli %lc1, %c256 : index
      %qb1 = arith.muli %q, %c196608 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<196608xf32>
      %lt0 = arith.cmpi ult, %c, %c768 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<393216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<5120xf32, strided<[1], offset: ?>>, %buf1: memref<5120xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<5120xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<5120xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @rnn(%w: memref<393216xf32>, %bias: memref<1536xf32>, %gx: memref<7864320xf32>, %h0: memref<5120xf32>, %c0: memref<5120xf32>, %out: memref<2621440xf32>, %cn: memref<5120xf32>, %hn: memref<5120xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %ks = arith.constant 128 : index
    %slices = arith.constant 2 : index
    %batch = arith.constant 10 : index
    %hidden = arith.constant 256 : index
    %rows = arith.constant 768 : index
    %dirs = arith.constant 2 : index
    %last = arith.constant 511 : index
    %steps = arith.constant 512 : index
    %cells = arith.constant 5120 : index
    %off0 = arith.constant 0 : index
    %off1 = arith.constant 256 : index
    %off2 = arith.constant 512 : index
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
            %gate0_wv = memref.load %w[%gate0_wi] : memref<393216xf32>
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
        %gate0_bv = memref.load %bias[%gate0_m] : memref<1536xf32>
        %gate0_gh = arith.addf %gate0_total, %gate0_bv : f32
        %gate0_gxi = arith.addi %cgxb, %gate0_hj : index
        %gate0_gx = memref.load %gx[%gate0_gxi] : memref<7864320xf32>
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
            %gate1_wv = memref.load %w[%gate1_wi] : memref<393216xf32>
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
        %gate1_bv = memref.load %bias[%gate1_m] : memref<1536xf32>
        %gate1_gh = arith.addf %gate1_total, %gate1_bv : f32
        %gate1_gxi = arith.addi %cgxb, %gate1_hj : index
        %gate1_gx = memref.load %gx[%gate1_gxi] : memref<7864320xf32>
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
            %gate2_wv = memref.load %w[%gate2_wi] : memref<393216xf32>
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
        %gate2_bv = memref.load %bias[%gate2_m] : memref<1536xf32>
        %gate2_gh = arith.addf %gate2_total, %gate2_bv : f32
        %gate2_gxi = arith.addi %cgxb, %gate2_hj : index
        %gate2_gx = memref.load %gx[%gate2_gxi] : memref<7864320xf32>
        %h0j = arith.addi %sbase, %cj : index
        %prevj = arith.addi %pbase, %cj : index
        %hprev = scf.if %first -> (f32) {
          %hpreva = memref.load %h0[%h0j] : memref<5120xf32>
          scf.yield %hpreva : f32
        } else {
          %hprevb = memref.load %out[%prevj] : memref<2621440xf32>
          scf.yield %hprevb : f32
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
        memref.store %gate2_gh, %out[%coi] : memref<2621440xf32>
        %reset_gh = arith.mulf %gate2_gh, %gate0_r : f32
        %candidate_pre = arith.addf %gate2_gx, %reset_gh : f32
        %cell_f0 = arith.constant 0x00000000 : f32
        %cell_f1 = arith.constant 0x3F800000 : f32
        %cell_f2 = arith.constant 0x40000000 : f32
        %cell_fm2 = arith.constant 0xC0000000 : f32
        %cell_fm1 = arith.constant 0xBF800000 : f32
        %cell_t_n = arith.cmpf ogt, %cell_f0, %candidate_pre : f32
        %cell_t_d = arith.mulf %candidate_pre, %cell_f2 : f32
        %cell_t_m = arith.mulf %candidate_pre, %cell_fm2 : f32
        %cell_t_t = arith.select %cell_t_n, %cell_t_d, %cell_t_m : f32
        %cell_t_e = math.exp %cell_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %cell_t_a = arith.subf %cell_f1, %cell_t_e : f32
        %cell_t_b = arith.addf %cell_f1, %cell_t_e : f32
        %cell_t_q = arith.divf %cell_t_a, %cell_t_b : f32
        %cell_t_f = arith.mulf %cell_t_q, %cell_fm1 : f32
        %cell_r = arith.select %cell_t_n, %cell_t_f, %cell_t_q : f32
        %hidden_difference = arith.subf %hprev, %cell_r : f32
        %updated_difference = arith.mulf %hidden_difference, %gate1_r : f32
        %hnew = arith.addf %updated_difference, %cell_r : f32
        memref.store %hnew, %out[%coi] : memref<2621440xf32>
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

  func.func @tensor_op_0(%buf0: memref<2560xf32, strided<[1], offset: ?>>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_2(%in_0: memref<393216xf32>, %in_1: memref<393216xf32>, %output: memref<786432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c786432 = arith.constant 786432 : index
    %c512 = arith.constant 512 : index
    %c1536 = arith.constant 1536 : index
    %c768 = arith.constant 768 : index
    %c393216 = arith.constant 393216 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c786432 : index
      %cr = arith.divui %i, %c512 : index
      %c = arith.remui %cr, %c1536 : index
      %r = arith.remui %i, %c512 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c768 : index
      %cb0 = arith.muli %lc0, %c512 : index
      %qb0 = arith.muli %q, %c393216 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<393216xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c768 : index
      %cb1 = arith.muli %lc1, %c512 : index
      %qb1 = arith.muli %q, %c393216 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<393216xf32>
      %lt0 = arith.cmpi ult, %c, %c768 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<786432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm_0(%a: memref<2621440xf32>, %b: memref<786432xf32>, %c: memref<7864320xf32>, %bias: memref<1536xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 1536 : index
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
          %bv = memref.load %b[%b_index] : memref<786432xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1536xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<7864320xf32>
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
}
