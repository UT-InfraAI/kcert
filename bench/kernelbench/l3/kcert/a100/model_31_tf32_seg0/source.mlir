module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s6: memref<4194304xf32>, %s7: memref<4194304xf32>, %s0: memref<49152xf32>, %s1: memref<384xf32>, %ws_bmm_pack_a_4194304_s5: memref<4194304xf32>, %ws_bmm_pack_b_4194304_s5: memref<4194304xf32>, %s13: memref<2147483648xf32>, %ws_bmm_tns_x_8388608_s8: memref<8388608xf32>, %s15: memref<4194304xf32>, %s2: memref<16384xf32>, %s3: memref<128xf32>, %s4: memref<128xf32>, %s5: memref<128xf32>, %s19: memref<4194304xf32>) {
    %c4194304 = arith.constant 4194304 : index
    %c32768 = arith.constant 32768 : index
    %c384 = arith.constant 384 : index
    %c128 = arith.constant 128 : index
    %c12582912 = arith.constant 12582912 : index
    %c0 = arith.constant 0 : index
    %c16384 = arith.constant 16384 : index
    %c32 = arith.constant 32 : index
    %c524288 = arith.constant 524288 : index
    %c268435456 = arith.constant 268435456 : index
    %c1048576 = arith.constant 1048576 : index
    %c536870912 = arith.constant 536870912 : index
    %c1572864 = arith.constant 1572864 : index
    %c805306368 = arith.constant 805306368 : index
    %c2097152 = arith.constant 2097152 : index
    %c1073741824 = arith.constant 1073741824 : index
    %c2621440 = arith.constant 2621440 : index
    %c1342177280 = arith.constant 1342177280 : index
    %c3145728 = arith.constant 3145728 : index
    %c1610612736 = arith.constant 1610612736 : index
    %c3670016 = arith.constant 3670016 : index
    %c1879048192 = arith.constant 1879048192 : index
    %c65536 = arith.constant 65536 : index
    %c8388608 = arith.constant 8388608 : index
    %c64 = arith.constant 64 : index
    %c5242880 = arith.constant 5242880 : index
    %c6291456 = arith.constant 6291456 : index
    %c7340032 = arith.constant 7340032 : index
    %s8 = memref.alloc() : memref<12582912xf32>
    %s9 = memref.alloc() : memref<12582912xf32>
    %s10 = memref.alloc() : memref<12582912xf32>
    %s11 = memref.alloc() : memref<4194304xf32>
    %s12 = memref.alloc() : memref<2147483648xf32>
    %ws_softmax_8388608_pm_s6 = memref.alloc() : memref<8388608xf32>
    %ws_softmax_8388608_ps_s6 = memref.alloc() : memref<8388608xf32>
    %softmax_25_maximum = memref.alloc() : memref<131072xf32>
    %softmax_25_total = memref.alloc() : memref<131072xf32>
    %ws_bmm_tns_c_8388608_s8 = memref.alloc() : memref<8388608xf32>
    %s14 = memref.alloc() : memref<4194304xf32>
    %s16 = memref.alloc() : memref<4194304xf32>
    %s18 = memref.alloc() : memref<4194304xf32>
    %sv_s10_0 = memref.subview %s10[%c0][4194304][1] : memref<12582912xf32> to memref<4194304xf32, strided<[1], offset: ?>>
    %sv_s10_4194304 = memref.subview %s10[%c4194304][4194304][1] : memref<12582912xf32> to memref<4194304xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_0 = memref.subview %ws_bmm_pack_a_4194304_s5[%c0][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_0 = memref.subview %ws_bmm_pack_b_4194304_s5[%c0][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_0 = memref.subview %s12[%c0][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_524288 = memref.subview %ws_bmm_pack_a_4194304_s5[%c524288][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_524288 = memref.subview %ws_bmm_pack_b_4194304_s5[%c524288][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_268435456 = memref.subview %s12[%c268435456][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_1048576 = memref.subview %ws_bmm_pack_a_4194304_s5[%c1048576][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_1048576 = memref.subview %ws_bmm_pack_b_4194304_s5[%c1048576][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_536870912 = memref.subview %s12[%c536870912][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_1572864 = memref.subview %ws_bmm_pack_a_4194304_s5[%c1572864][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_1572864 = memref.subview %ws_bmm_pack_b_4194304_s5[%c1572864][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_805306368 = memref.subview %s12[%c805306368][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_2097152 = memref.subview %ws_bmm_pack_a_4194304_s5[%c2097152][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_2097152 = memref.subview %ws_bmm_pack_b_4194304_s5[%c2097152][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_1073741824 = memref.subview %s12[%c1073741824][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_2621440 = memref.subview %ws_bmm_pack_a_4194304_s5[%c2621440][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_2621440 = memref.subview %ws_bmm_pack_b_4194304_s5[%c2621440][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_1342177280 = memref.subview %s12[%c1342177280][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_3145728 = memref.subview %ws_bmm_pack_a_4194304_s5[%c3145728][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_3145728 = memref.subview %ws_bmm_pack_b_4194304_s5[%c3145728][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_1610612736 = memref.subview %s12[%c1610612736][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_a_4194304_s5_3670016 = memref.subview %ws_bmm_pack_a_4194304_s5[%c3670016][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_pack_b_4194304_s5_3670016 = memref.subview %ws_bmm_pack_b_4194304_s5[%c3670016][524288][1] : memref<4194304xf32> to memref<524288xf32, strided<[1], offset: ?>>
    %sv_s12_1879048192 = memref.subview %s12[%c1879048192][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_s12_0_0 = memref.subview %s12[%c0][1073741824][1] : memref<2147483648xf32> to memref<1073741824xf32, strided<[1], offset: ?>>
    %sv_softmax_25_maximum_0 = memref.subview %softmax_25_maximum[%c0][65536][1] : memref<131072xf32> to memref<65536xf32, strided<[1], offset: ?>>
    %sv_softmax_25_total_0 = memref.subview %softmax_25_total[%c0][65536][1] : memref<131072xf32> to memref<65536xf32, strided<[1], offset: ?>>
    %sv_s12_1073741824_0 = memref.subview %s12[%c1073741824][1073741824][1] : memref<2147483648xf32> to memref<1073741824xf32, strided<[1], offset: ?>>
    %sv_softmax_25_maximum_65536 = memref.subview %softmax_25_maximum[%c65536][65536][1] : memref<131072xf32> to memref<65536xf32, strided<[1], offset: ?>>
    %sv_softmax_25_total_65536 = memref.subview %softmax_25_total[%c65536][65536][1] : memref<131072xf32> to memref<65536xf32, strided<[1], offset: ?>>
    %sv_s13_0 = memref.subview %s13[%c0][1073741824][1] : memref<2147483648xf32> to memref<1073741824xf32, strided<[1], offset: ?>>
    %sv_s13_1073741824 = memref.subview %s13[%c1073741824][1073741824][1] : memref<2147483648xf32> to memref<1073741824xf32, strided<[1], offset: ?>>
    %sv_s10_8388608 = memref.subview %s10[%c8388608][4194304][1] : memref<12582912xf32> to memref<4194304xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_0 = memref.subview %ws_bmm_tns_x_8388608_s8[%c0][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_0_0 = memref.subview %s13[%c0][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_0 = memref.subview %ws_bmm_tns_c_8388608_s8[%c0][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_1048576 = memref.subview %ws_bmm_tns_x_8388608_s8[%c1048576][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_268435456 = memref.subview %s13[%c268435456][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_1048576 = memref.subview %ws_bmm_tns_c_8388608_s8[%c1048576][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_2097152 = memref.subview %ws_bmm_tns_x_8388608_s8[%c2097152][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_536870912 = memref.subview %s13[%c536870912][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_2097152 = memref.subview %ws_bmm_tns_c_8388608_s8[%c2097152][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_3145728 = memref.subview %ws_bmm_tns_x_8388608_s8[%c3145728][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_805306368 = memref.subview %s13[%c805306368][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_3145728 = memref.subview %ws_bmm_tns_c_8388608_s8[%c3145728][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_4194304 = memref.subview %ws_bmm_tns_x_8388608_s8[%c4194304][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_1073741824_0 = memref.subview %s13[%c1073741824][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_4194304 = memref.subview %ws_bmm_tns_c_8388608_s8[%c4194304][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_5242880 = memref.subview %ws_bmm_tns_x_8388608_s8[%c5242880][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_1342177280 = memref.subview %s13[%c1342177280][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_5242880 = memref.subview %ws_bmm_tns_c_8388608_s8[%c5242880][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_6291456 = memref.subview %ws_bmm_tns_x_8388608_s8[%c6291456][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_1610612736 = memref.subview %s13[%c1610612736][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_6291456 = memref.subview %ws_bmm_tns_c_8388608_s8[%c6291456][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_x_8388608_s8_7340032 = memref.subview %ws_bmm_tns_x_8388608_s8[%c7340032][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_s13_1879048192 = memref.subview %s13[%c1879048192][268435456][1] : memref<2147483648xf32> to memref<268435456xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_7340032 = memref.subview %ws_bmm_tns_c_8388608_s8[%c7340032][1048576][1] : memref<8388608xf32> to memref<1048576xf32, strided<[1], offset: ?>>
    %sv_ws_bmm_tns_c_8388608_s8_0_0 = memref.subview %ws_bmm_tns_c_8388608_s8[%c0][7864320][1] : memref<8388608xf32> to memref<7864320xf32, strided<[1], offset: ?>>
    func.call @tensor_op(%s6, %s7, %c4194304) {kcert.stage = "s0_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @l3_bmm(%s7, %s0, %s8, %c32768, %c384, %c128) {kcert.stage = "s1_archived_bmm_single"} : (memref<4194304xf32>, memref<49152xf32>, memref<12582912xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s8, %s1, %s9, %c12582912) {kcert.stage = "s2_archived_elementwise"} : (memref<12582912xf32>, memref<384xf32>, memref<12582912xf32>, index) -> ()
    func.call @tensor_op_1(%s9, %s10, %c12582912) {kcert.stage = "s3_archived_elementwise"} : (memref<12582912xf32>, memref<12582912xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s10_0, %s11, %c4194304) {kcert.stage = "s4_archived_elementwise"} : (memref<4194304xf32, strided<[1], offset: ?>>, memref<4194304xf32>, index) -> ()
    func.call @tensor_op_3(%s11, %ws_bmm_pack_a_4194304_s5, %c4194304) {kcert.stage = "s5_archived_bmm_single_0"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @tensor_op_4(%sv_s10_4194304, %ws_bmm_pack_b_4194304_s5, %c4194304) {kcert.stage = "s5_archived_bmm_single_1"} : (memref<4194304xf32, strided<[1], offset: ?>>, memref<4194304xf32>, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_0, %sv_ws_bmm_pack_b_4194304_s5_0, %sv_s12_0, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_2"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_524288, %sv_ws_bmm_pack_b_4194304_s5_524288, %sv_s12_268435456, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_3"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_1048576, %sv_ws_bmm_pack_b_4194304_s5_1048576, %sv_s12_536870912, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_4"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_1572864, %sv_ws_bmm_pack_b_4194304_s5_1572864, %sv_s12_805306368, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_5"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_2097152, %sv_ws_bmm_pack_b_4194304_s5_2097152, %sv_s12_1073741824, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_6"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_2621440, %sv_ws_bmm_pack_b_4194304_s5_2621440, %sv_s12_1342177280, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_7"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_3145728, %sv_ws_bmm_pack_b_4194304_s5_3145728, %sv_s12_1610612736, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_8"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @l3_bmm_0(%sv_ws_bmm_pack_a_4194304_s5_3670016, %sv_ws_bmm_pack_b_4194304_s5_3670016, %sv_s12_1879048192, %c16384, %c16384, %c32) {kcert.stage = "s5_archived_bmm_single_9"} : (memref<524288xf32, strided<[1], offset: ?>>, memref<524288xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @softmax_partial(%sv_s12_0_0, %ws_softmax_8388608_pm_s6, %ws_softmax_8388608_ps_s6, %c65536) {kcert.stage = "s6_archived_softmax_online_0"} : (memref<1073741824xf32, strided<[1], offset: ?>>, memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @softmax_combine(%ws_softmax_8388608_pm_s6, %ws_softmax_8388608_ps_s6, %sv_softmax_25_maximum_0, %sv_softmax_25_total_0, %c65536) {kcert.stage = "s6_archived_softmax_online_1"} : (memref<8388608xf32>, memref<8388608xf32>, memref<65536xf32, strided<[1], offset: ?>>, memref<65536xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @softmax_partial(%sv_s12_1073741824_0, %ws_softmax_8388608_pm_s6, %ws_softmax_8388608_ps_s6, %c65536) {kcert.stage = "s6_archived_softmax_online_2"} : (memref<1073741824xf32, strided<[1], offset: ?>>, memref<8388608xf32>, memref<8388608xf32>, index) -> ()
    func.call @softmax_combine(%ws_softmax_8388608_pm_s6, %ws_softmax_8388608_ps_s6, %sv_softmax_25_maximum_65536, %sv_softmax_25_total_65536, %c65536) {kcert.stage = "s6_archived_softmax_online_3"} : (memref<8388608xf32>, memref<8388608xf32>, memref<65536xf32, strided<[1], offset: ?>>, memref<65536xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @softmax_apply(%sv_s12_0_0, %sv_softmax_25_maximum_0, %sv_softmax_25_total_0, %sv_s13_0, %c1073741824) {kcert.stage = "s7_archived_softmax_apply_0"} : (memref<1073741824xf32, strided<[1], offset: ?>>, memref<65536xf32, strided<[1], offset: ?>>, memref<65536xf32, strided<[1], offset: ?>>, memref<1073741824xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @softmax_apply(%sv_s12_1073741824_0, %sv_softmax_25_maximum_65536, %sv_softmax_25_total_65536, %sv_s13_1073741824, %c1073741824) {kcert.stage = "s7_archived_softmax_apply_1"} : (memref<1073741824xf32, strided<[1], offset: ?>>, memref<65536xf32, strided<[1], offset: ?>>, memref<65536xf32, strided<[1], offset: ?>>, memref<1073741824xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @tensor_op_5(%sv_s10_8388608, %ws_bmm_tns_x_8388608_s8, %c8388608) {kcert.stage = "s8_archived_bmm_tn_single_0"} : (memref<4194304xf32, strided<[1], offset: ?>>, memref<8388608xf32>, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_0, %sv_s13_0_0, %sv_ws_bmm_tns_c_8388608_s8_0, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_1"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_1048576, %sv_s13_268435456, %sv_ws_bmm_tns_c_8388608_s8_1048576, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_2"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_2097152, %sv_s13_536870912, %sv_ws_bmm_tns_c_8388608_s8_2097152, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_3"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_3145728, %sv_s13_805306368, %sv_ws_bmm_tns_c_8388608_s8_3145728, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_4"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_4194304, %sv_s13_1073741824_0, %sv_ws_bmm_tns_c_8388608_s8_4194304, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_5"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_5242880, %sv_s13_1342177280, %sv_ws_bmm_tns_c_8388608_s8_5242880, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_6"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_6291456, %sv_s13_1610612736, %sv_ws_bmm_tns_c_8388608_s8_6291456, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_7"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @split_partials(%sv_ws_bmm_tns_x_8388608_s8_7340032, %sv_s13_1879048192, %sv_ws_bmm_tns_c_8388608_s8_7340032, %c64, %c16384, %c16384) {kcert.stage = "s8_archived_bmm_tn_single_8"} : (memref<1048576xf32, strided<[1], offset: ?>>, memref<268435456xf32, strided<[1], offset: ?>>, memref<1048576xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @tensor_op_6(%sv_ws_bmm_tns_c_8388608_s8_0_0, %s14, %c4194304) {kcert.stage = "s8_archived_bmm_tn_single_9"} : (memref<7864320xf32, strided<[1], offset: ?>>, memref<4194304xf32>, index) -> ()
    func.call @tensor_op_7(%s14, %s15, %c4194304) {kcert.stage = "s9_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @split_partials_0(%s15, %s2, %s16, %s3, %c32768, %c128, %c128) {kcert.stage = "s10_archived_gemm_splitk"} : (memref<4194304xf32>, memref<16384xf32>, memref<4194304xf32>, memref<128xf32>, index, index, index) -> ()
    func.call @tensor_op_8(%s16, %s6, %s18, %c4194304) {kcert.stage = "s11_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @layernorm_row(%s18, %s4, %s5, %s19, %c32768) {kcert.stage = "s12_archived_layernorm_row"} : (memref<4194304xf32>, memref<128xf32>, memref<128xf32>, memref<4194304xf32>, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c2097152 = arith.constant 2097152 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c128 : index
      %a0_t2 = arith.muli %a0_c2, %c16384 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c2097152 : index
      %a0_q0 = arith.divui %i, %c256 : index
      %a0_c0 = arith.remui %a0_q0, %c16384 : index
      %a0_t0 = arith.muli %a0_c0, %c1 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<4194304xf32>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<4194304xf32>, %b: memref<49152xf32>, %c: memref<12582912xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 384 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<49152xf32>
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
        memref.store %dot, %c[%c_index] : memref<12582912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<12582912xf32>, %buf1: memref<384xf32>, %buf2: memref<12582912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<12582912xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c384 : index
      %a1_t2 = arith.muli %a1_c2, %c1 : index
      %x1 = memref.load %buf1[%a1_t2] : memref<384xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<12582912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<12582912xf32>, %buf1: memref<12582912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c384 = arith.constant 384 : index
    %c768 = arith.constant 768 : index
    %c16384 = arith.constant 16384 : index
    %c4194304 = arith.constant 4194304 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c128 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c128 : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c384 : index
      %a0_q1 = arith.divui %i, %c256 : index
      %a0_c1 = arith.remui %a0_q1, %c16384 : index
      %a0_t1 = arith.muli %a0_c1, %c768 : index
      %a0_q0 = arith.divui %i, %c4194304 : index
      %a0_c0 = arith.remui %a0_q0, %c3 : index
      %a0_t0 = arith.muli %a0_c0, %c128 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<12582912xf32>
      memref.store %x0, %buf1[%i] : memref<12582912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<4194304xf32, strided<[1], offset: ?>>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3E3504F3 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32, strided<[1], offset: ?>>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c524288 = arith.constant 524288 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c32 : index
      %a0_c1 = arith.remui %a0_q1, %c16384 : index
      %a0_t1 = arith.muli %a0_c1, %c256 : index
      %a0_q0 = arith.divui %i, %c524288 : index
      %a0_c0 = arith.remui %a0_q0, %c8 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<4194304xf32>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<4194304xf32, strided<[1], offset: ?>>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c524288 = arith.constant 524288 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c16384 : index
      %a0_t2 = arith.muli %a0_c2, %c256 : index
      %a0_q1 = arith.divui %i, %c16384 : index
      %a0_c1 = arith.remui %a0_q1, %c32 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c524288 : index
      %a0_c0 = arith.remui %a0_q0, %c8 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<4194304xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_0(%a: memref<524288xf32, strided<[1], offset: ?>>, %b: memref<524288xf32, strided<[1], offset: ?>>, %c: memref<268435456xf32, strided<[1], offset: ?>>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 16384 : index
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
          %av = memref.load %a[%a_index] : memref<524288xf32, strided<[1], offset: ?>>
          %bv = memref.load %b[%b_index] : memref<524288xf32, strided<[1], offset: ?>>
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
        memref.store %dot, %c[%c_index] : memref<268435456xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_partial(%x: memref<1073741824xf32, strided<[1], offset: ?>>, %pm: memref<8388608xf32>, %ps: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %steps = arith.constant 8 : index
    %columns = arith.constant 2048 : index
    %packets = arith.constant 128 : index
    %lanes = arith.constant 16 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %lane4 = arith.constant 4 : index
    %lane5 = arith.constant 5 : index
    %lane6 = arith.constant 6 : index
    %lane7 = arith.constant 7 : index
    %lane8 = arith.constant 8 : index
    %lane9 = arith.constant 9 : index
    %lane10 = arith.constant 10 : index
    %lane11 = arith.constant 11 : index
    %lane12 = arith.constant 12 : index
    %lane13 = arith.constant 13 : index
    %lane14 = arith.constant 14 : index
    %lane15 = arith.constant 15 : index
    %row_pitch = arith.constant 16384 : index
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
          %index7 = arith.addi %index0, %lane7 : index
          %index8 = arith.addi %index0, %lane8 : index
          %index9 = arith.addi %index0, %lane9 : index
          %index10 = arith.addi %index0, %lane10 : index
          %index11 = arith.addi %index0, %lane11 : index
          %index12 = arith.addi %index0, %lane12 : index
          %index13 = arith.addi %index0, %lane13 : index
          %index14 = arith.addi %index0, %lane14 : index
          %index15 = arith.addi %index0, %lane15 : index
          %v0 = memref.load %x[%index0] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v1 = memref.load %x[%index1] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v2 = memref.load %x[%index2] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v3 = memref.load %x[%index3] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v4 = memref.load %x[%index4] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v5 = memref.load %x[%index5] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v6 = memref.load %x[%index6] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v7 = memref.load %x[%index7] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v8 = memref.load %x[%index8] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v9 = memref.load %x[%index9] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v10 = memref.load %x[%index10] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v11 = memref.load %x[%index11] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v12 = memref.load %x[%index12] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v13 = memref.load %x[%index13] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v14 = memref.load %x[%index14] : memref<1073741824xf32, strided<[1], offset: ?>>
          %v15 = memref.load %x[%index15] : memref<1073741824xf32, strided<[1], offset: ?>>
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
          %mx6 = arith.select %un6, %v6, %or6 : f32
          %gt7 = arith.cmpf ogt, %v7, %mx6 : f32
          %un7 = arith.cmpf uno, %v7, %v7 : f32
          %or7 = arith.select %gt7, %v7, %mx6 : f32
          %mx7 = arith.select %un7, %v7, %or7 : f32
          %gt8 = arith.cmpf ogt, %v8, %mx7 : f32
          %un8 = arith.cmpf uno, %v8, %v8 : f32
          %or8 = arith.select %gt8, %v8, %mx7 : f32
          %mx8 = arith.select %un8, %v8, %or8 : f32
          %gt9 = arith.cmpf ogt, %v9, %mx8 : f32
          %un9 = arith.cmpf uno, %v9, %v9 : f32
          %or9 = arith.select %gt9, %v9, %mx8 : f32
          %mx9 = arith.select %un9, %v9, %or9 : f32
          %gt10 = arith.cmpf ogt, %v10, %mx9 : f32
          %un10 = arith.cmpf uno, %v10, %v10 : f32
          %or10 = arith.select %gt10, %v10, %mx9 : f32
          %mx10 = arith.select %un10, %v10, %or10 : f32
          %gt11 = arith.cmpf ogt, %v11, %mx10 : f32
          %un11 = arith.cmpf uno, %v11, %v11 : f32
          %or11 = arith.select %gt11, %v11, %mx10 : f32
          %mx11 = arith.select %un11, %v11, %or11 : f32
          %gt12 = arith.cmpf ogt, %v12, %mx11 : f32
          %un12 = arith.cmpf uno, %v12, %v12 : f32
          %or12 = arith.select %gt12, %v12, %mx11 : f32
          %mx12 = arith.select %un12, %v12, %or12 : f32
          %gt13 = arith.cmpf ogt, %v13, %mx12 : f32
          %un13 = arith.cmpf uno, %v13, %v13 : f32
          %or13 = arith.select %gt13, %v13, %mx12 : f32
          %mx13 = arith.select %un13, %v13, %or13 : f32
          %gt14 = arith.cmpf ogt, %v14, %mx13 : f32
          %un14 = arith.cmpf uno, %v14, %v14 : f32
          %or14 = arith.select %gt14, %v14, %mx13 : f32
          %mx14 = arith.select %un14, %v14, %or14 : f32
          %gt15 = arith.cmpf ogt, %v15, %mx14 : f32
          %un15 = arith.cmpf uno, %v15, %v15 : f32
          %or15 = arith.select %gt15, %v15, %mx14 : f32
          %a_next = arith.select %un15, %v15, %or15 : f32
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
          %r6 = arith.addf %r5, %t6 : f32
          %lowest7 = arith.cmpf ole, %v7, %negative_infinity : f32
          %d7 = arith.subf %v7, %a_next : f32
          %e7 = math.exp %d7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t7 = arith.select %lowest7, %positive_zero, %e7 : f32
          %r7 = arith.addf %r6, %t7 : f32
          %lowest8 = arith.cmpf ole, %v8, %negative_infinity : f32
          %d8 = arith.subf %v8, %a_next : f32
          %e8 = math.exp %d8 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t8 = arith.select %lowest8, %positive_zero, %e8 : f32
          %r8 = arith.addf %r7, %t8 : f32
          %lowest9 = arith.cmpf ole, %v9, %negative_infinity : f32
          %d9 = arith.subf %v9, %a_next : f32
          %e9 = math.exp %d9 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t9 = arith.select %lowest9, %positive_zero, %e9 : f32
          %r9 = arith.addf %r8, %t9 : f32
          %lowest10 = arith.cmpf ole, %v10, %negative_infinity : f32
          %d10 = arith.subf %v10, %a_next : f32
          %e10 = math.exp %d10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t10 = arith.select %lowest10, %positive_zero, %e10 : f32
          %r10 = arith.addf %r9, %t10 : f32
          %lowest11 = arith.cmpf ole, %v11, %negative_infinity : f32
          %d11 = arith.subf %v11, %a_next : f32
          %e11 = math.exp %d11 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t11 = arith.select %lowest11, %positive_zero, %e11 : f32
          %r11 = arith.addf %r10, %t11 : f32
          %lowest12 = arith.cmpf ole, %v12, %negative_infinity : f32
          %d12 = arith.subf %v12, %a_next : f32
          %e12 = math.exp %d12 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t12 = arith.select %lowest12, %positive_zero, %e12 : f32
          %r12 = arith.addf %r11, %t12 : f32
          %lowest13 = arith.cmpf ole, %v13, %negative_infinity : f32
          %d13 = arith.subf %v13, %a_next : f32
          %e13 = math.exp %d13 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t13 = arith.select %lowest13, %positive_zero, %e13 : f32
          %r13 = arith.addf %r12, %t13 : f32
          %lowest14 = arith.cmpf ole, %v14, %negative_infinity : f32
          %d14 = arith.subf %v14, %a_next : f32
          %e14 = math.exp %d14 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t14 = arith.select %lowest14, %positive_zero, %e14 : f32
          %r14 = arith.addf %r13, %t14 : f32
          %lowest15 = arith.cmpf ole, %v15, %negative_infinity : f32
          %d15 = arith.subf %v15, %a_next : f32
          %e15 = math.exp %d15 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t15 = arith.select %lowest15, %positive_zero, %e15 : f32
          %b_next = arith.addf %r14, %t15 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %m, %pm[%out_index] : memref<8388608xf32>
        memref.store %s, %ps[%out_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_combine(%pm: memref<8388608xf32>, %ps: memref<8388608xf32>, %maximum: memref<65536xf32, strided<[1], offset: ?>>, %total: memref<65536xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 128 : index
    %row_pitch = arith.constant 128 : index
    %initial_max = arith.constant 0xFF800000 : f32
    %initial_sum = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      scf.for %column = %zero to %one step %one {
        %folded_max = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_max) -> (f32) {
          %index = arith.addi %base, %fold : index
          %value = memref.load %pm[%index] : memref<8388608xf32>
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
          %partial_max = memref.load %pm[%index] : memref<8388608xf32>
          %partial_sum = memref.load %ps[%index] : memref<8388608xf32>
          %difference = arith.subf %partial_max, %shift : f32
          %scale = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %term = arith.mulf %partial_sum, %scale : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "loop0.0.1"}
        %sum = arith.addf %initial_sum, %folded : f32
        %out_index = arith.addi %row, %column : index
        memref.store %shift, %maximum[%out_index] : memref<65536xf32, strided<[1], offset: ?>>
        memref.store %sum, %total[%out_index] : memref<65536xf32, strided<[1], offset: ?>>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_apply(%x: memref<1073741824xf32, strided<[1], offset: ?>>, %maximum: memref<65536xf32, strided<[1], offset: ?>>, %total: memref<65536xf32, strided<[1], offset: ?>>, %y: memref<1073741824xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %len = arith.constant 16384 : index
    %fone = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %len : index
      %max = memref.load %maximum[%row] : memref<65536xf32, strided<[1], offset: ?>>
      %sum = memref.load %total[%row] : memref<65536xf32, strided<[1], offset: ?>>
      %xv = memref.load %x[%i] : memref<1073741824xf32, strided<[1], offset: ?>>
      %d = arith.subf %xv, %max : f32
      %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %inverse = arith.divf %fone, %sum : f32
      %q = arith.mulf %e, %inverse : f32
      memref.store %q, %y[%i] : memref<1073741824xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<4194304xf32, strided<[1], offset: ?>>, %buf1: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c1048576 = arith.constant 1048576 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c16384 : index
      %a0_t3 = arith.muli %a0_c3, %c256 : index
      %a0_q2 = arith.divui %i, %c16384 : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q0 = arith.divui %i, %c1048576 : index
      %a0_c0 = arith.remui %a0_q0, %c8 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<4194304xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<1048576xf32, strided<[1], offset: ?>>, %b: memref<268435456xf32, strided<[1], offset: ?>>, %c: memref<1048576xf32, strided<[1], offset: ?>>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 16384 : index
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
          %av = memref.load %a[%a_index] : memref<1048576xf32, strided<[1], offset: ?>>
          %bv = memref.load %b[%b_index] : memref<268435456xf32, strided<[1], offset: ?>>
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
        memref.store %dot, %c[%c_index] : memref<1048576xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<7864320xf32, strided<[1], offset: ?>>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %c16384 = arith.constant 16384 : index
    %c524288 = arith.constant 524288 : index
    %c1048576 = arith.constant 1048576 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c16384 : index
      %a0_q1 = arith.divui %i, %c32 : index
      %a0_c1 = arith.remui %a0_q1, %c16384 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c524288 : index
      %a0_c0 = arith.remui %a0_q0, %c8 : index
      %a0_t0 = arith.muli %a0_c0, %c1048576 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<7864320xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c524288 = arith.constant 524288 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c32 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c524288 : index
      %a0_q0 = arith.divui %i, %c256 : index
      %a0_c0 = arith.remui %a0_q0, %c16384 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<4194304xf32>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<4194304xf32>, %b: memref<16384xf32>, %c: memref<4194304xf32>, %bias: memref<128xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<128xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_8(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %buf2: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c2097152 = arith.constant 2097152 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c128 : index
      %a1_t2 = arith.muli %a1_c2, %c16384 : index
      %a1_q1 = arith.divui %i, %c128 : index
      %a1_c1 = arith.remui %a1_q1, %c2 : index
      %a1_t1 = arith.muli %a1_c1, %c2097152 : index
      %a1_q0 = arith.divui %i, %c256 : index
      %a1_c0 = arith.remui %a1_q0, %c16384 : index
      %a1_t0 = arith.muli %a1_c0, %c1 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<4194304xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @layernorm_row(%x: memref<4194304xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %y: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 128 : index
    %steps = arith.constant 4 : index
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
    %width_word = arith.constant 0x43000000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<4194304xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<4194304xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<4194304xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<4194304xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<4194304xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<4194304xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<4194304xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<4194304xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<4194304xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<4194304xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<4194304xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<4194304xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<4194304xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<4194304xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<4194304xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<4194304xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<4194304xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<4194304xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<4194304xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<4194304xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<4194304xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<4194304xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<4194304xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<4194304xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<4194304xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<4194304xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<4194304xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<4194304xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<4194304xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<4194304xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<4194304xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<4194304xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<4194304xf32>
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
          %qvalue0 = memref.load %x[%qindex0] : memref<4194304xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<4194304xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<4194304xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<4194304xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<4194304xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<4194304xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<4194304xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<4194304xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<4194304xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<4194304xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<4194304xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<4194304xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<4194304xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<4194304xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<4194304xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<4194304xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<4194304xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<4194304xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<4194304xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<4194304xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<4194304xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<4194304xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<4194304xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<4194304xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<4194304xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<4194304xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<4194304xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<4194304xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<4194304xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<4194304xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<4194304xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<4194304xf32>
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
        %value = memref.load %x[%index] : memref<4194304xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<128xf32>
        %bias = memref.load %beta[%column] : memref<128xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<4194304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
