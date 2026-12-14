module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s79: memref<30720xf32>, %s1: memref<6144xf32>, %s2: memref<128xf32>, %s3: memref<1048576xf32>, %s4: memref<128xf32>, %s0: memref<128xf32>, %s5: memref<49152xf32>, %s6: memref<384xf32>, %s7: memref<16384xf32>, %s8: memref<128xf32>, %s13: memref<128xf32>, %s14: memref<128xf32>, %s9: memref<65536xf32>, %s10: memref<512xf32>, %s11: memref<65536xf32>, %s12: memref<128xf32>, %s15: memref<128xf32>, %s16: memref<128xf32>, %s17: memref<49152xf32>, %s18: memref<384xf32>, %s19: memref<16384xf32>, %s20: memref<128xf32>, %s25: memref<128xf32>, %s26: memref<128xf32>, %s21: memref<65536xf32>, %s22: memref<512xf32>, %s23: memref<65536xf32>, %s24: memref<128xf32>, %s27: memref<128xf32>, %s28: memref<128xf32>, %s29: memref<49152xf32>, %s30: memref<384xf32>, %s31: memref<16384xf32>, %s32: memref<128xf32>, %s37: memref<128xf32>, %s38: memref<128xf32>, %s33: memref<65536xf32>, %s34: memref<512xf32>, %s35: memref<65536xf32>, %s36: memref<128xf32>, %s39: memref<128xf32>, %s40: memref<128xf32>, %s41: memref<49152xf32>, %s42: memref<384xf32>, %s43: memref<16384xf32>, %s44: memref<128xf32>, %s49: memref<128xf32>, %s50: memref<128xf32>, %s45: memref<65536xf32>, %s46: memref<512xf32>, %s47: memref<65536xf32>, %s48: memref<128xf32>, %s51: memref<128xf32>, %s52: memref<128xf32>, %s53: memref<49152xf32>, %s54: memref<384xf32>, %s55: memref<16384xf32>, %s56: memref<128xf32>, %s61: memref<128xf32>, %s62: memref<128xf32>, %s57: memref<65536xf32>, %s58: memref<512xf32>, %s59: memref<65536xf32>, %s60: memref<128xf32>, %s63: memref<128xf32>, %s64: memref<128xf32>, %s65: memref<49152xf32>, %s66: memref<384xf32>, %s67: memref<16384xf32>, %s68: memref<128xf32>, %s73: memref<128xf32>, %s74: memref<128xf32>, %s69: memref<65536xf32>, %s70: memref<512xf32>, %s71: memref<65536xf32>, %s72: memref<128xf32>, %s75: memref<128xf32>, %s76: memref<128xf32>, %s77: memref<128000xf32>, %s215: memref<10000xf32>, %s78: memref<1000xf32>) {
    %c30720 = arith.constant 30720 : index
    %c640 = arith.constant 640 : index
    %c128 = arith.constant 128 : index
    %c48 = arith.constant 48 : index
    %c81920 = arith.constant 81920 : index
    %c4096 = arith.constant 4096 : index
    %c10 = arith.constant 10 : index
    %c256 = arith.constant 256 : index
    %c2560 = arith.constant 2560 : index
    %c20 = arith.constant 20 : index
    %c384 = arith.constant 384 : index
    %c7680 = arith.constant 7680 : index
    %c0 = arith.constant 0 : index
    %c80 = arith.constant 80 : index
    %c2 = arith.constant 2 : index
    %c32 = arith.constant 32 : index
    %c5120 = arith.constant 5120 : index
    %c2048 = arith.constant 2048 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_col_30720_s0 = memref.alloc() : memref<30720xf32>
    %ws_conv_part_81920_s0 = memref.alloc() : memref<81920xf32>
    %s80 = memref.alloc() : memref<81920xf32>
    %ws_s81_t_40960_s1 = memref.alloc() : memref<40960xf32>
    %s81 = memref.alloc() : memref<1280xf32>
    %s82 = memref.alloc() : memref<2560xf32>
    %s83 = memref.alloc() : memref<2560xf32>
    %s84 = memref.alloc() : memref<7680xf32>
    %s85 = memref.alloc() : memref<7680xf32>
    %s86 = memref.alloc() : memref<7680xf32>
    %s87 = memref.alloc() : memref<2560xf32>
    %s88 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_a_2560_s9 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_b_2560_s9 = memref.alloc() : memref<2560xf32>
    %s89 = memref.alloc() : memref<160xf32>
    %s90 = memref.alloc() : memref<160xf32>
    %ws_bmm_pack_b_2560_s12 = memref.alloc() : memref<2560xf32>
    %s91 = memref.alloc() : memref<2560xf32>
    %s92 = memref.alloc() : memref<2560xf32>
    %ws_s93_t_40960_s14 = memref.alloc() : memref<40960xf32>
    %s93 = memref.alloc() : memref<2560xf32>
    %s94 = memref.alloc() : memref<2560xf32>
    %s95 = memref.alloc() : memref<2560xf32>
    %ws_s98_t_81920_s18 = memref.alloc() : memref<81920xf32>
    %s99 = memref.alloc() : memref<10240xf32>
    %ws_s100_t_40960_s20 = memref.alloc() : memref<40960xf32>
    %s100 = memref.alloc() : memref<2560xf32>
    %s101 = memref.alloc() : memref<2560xf32>
    %s102 = memref.alloc() : memref<2560xf32>
    %s105 = memref.alloc() : memref<2560xf32>
    %s106 = memref.alloc() : memref<7680xf32>
    %s107 = memref.alloc() : memref<7680xf32>
    %s108 = memref.alloc() : memref<7680xf32>
    %s109 = memref.alloc() : memref<2560xf32>
    %s110 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_a_2560_s30 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_b_2560_s30 = memref.alloc() : memref<2560xf32>
    %s111 = memref.alloc() : memref<160xf32>
    %s112 = memref.alloc() : memref<160xf32>
    %ws_bmm_pack_b_2560_s33 = memref.alloc() : memref<2560xf32>
    %s113 = memref.alloc() : memref<2560xf32>
    %s114 = memref.alloc() : memref<2560xf32>
    %ws_s115_t_40960_s35 = memref.alloc() : memref<40960xf32>
    %s115 = memref.alloc() : memref<2560xf32>
    %s116 = memref.alloc() : memref<2560xf32>
    %s117 = memref.alloc() : memref<2560xf32>
    %ws_s120_t_81920_s39 = memref.alloc() : memref<81920xf32>
    %s121 = memref.alloc() : memref<10240xf32>
    %ws_s122_t_40960_s41 = memref.alloc() : memref<40960xf32>
    %s122 = memref.alloc() : memref<2560xf32>
    %s123 = memref.alloc() : memref<2560xf32>
    %s124 = memref.alloc() : memref<2560xf32>
    %s127 = memref.alloc() : memref<2560xf32>
    %s128 = memref.alloc() : memref<7680xf32>
    %s129 = memref.alloc() : memref<7680xf32>
    %s130 = memref.alloc() : memref<7680xf32>
    %s131 = memref.alloc() : memref<2560xf32>
    %s132 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_a_2560_s51 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_b_2560_s51 = memref.alloc() : memref<2560xf32>
    %s133 = memref.alloc() : memref<160xf32>
    %s134 = memref.alloc() : memref<160xf32>
    %ws_bmm_pack_b_2560_s54 = memref.alloc() : memref<2560xf32>
    %s135 = memref.alloc() : memref<2560xf32>
    %s136 = memref.alloc() : memref<2560xf32>
    %ws_s137_t_40960_s56 = memref.alloc() : memref<40960xf32>
    %s137 = memref.alloc() : memref<2560xf32>
    %s138 = memref.alloc() : memref<2560xf32>
    %s139 = memref.alloc() : memref<2560xf32>
    %ws_s142_t_81920_s60 = memref.alloc() : memref<81920xf32>
    %s143 = memref.alloc() : memref<10240xf32>
    %ws_s144_t_40960_s62 = memref.alloc() : memref<40960xf32>
    %s144 = memref.alloc() : memref<2560xf32>
    %s145 = memref.alloc() : memref<2560xf32>
    %s146 = memref.alloc() : memref<2560xf32>
    %s149 = memref.alloc() : memref<2560xf32>
    %s150 = memref.alloc() : memref<7680xf32>
    %s151 = memref.alloc() : memref<7680xf32>
    %s152 = memref.alloc() : memref<7680xf32>
    %s153 = memref.alloc() : memref<2560xf32>
    %s154 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_a_2560_s72 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_b_2560_s72 = memref.alloc() : memref<2560xf32>
    %s155 = memref.alloc() : memref<160xf32>
    %s156 = memref.alloc() : memref<160xf32>
    %ws_bmm_pack_b_2560_s75 = memref.alloc() : memref<2560xf32>
    %s157 = memref.alloc() : memref<2560xf32>
    %s158 = memref.alloc() : memref<2560xf32>
    %ws_s159_t_40960_s77 = memref.alloc() : memref<40960xf32>
    %s159 = memref.alloc() : memref<2560xf32>
    %s160 = memref.alloc() : memref<2560xf32>
    %s161 = memref.alloc() : memref<2560xf32>
    %ws_s164_t_81920_s81 = memref.alloc() : memref<81920xf32>
    %s165 = memref.alloc() : memref<10240xf32>
    %ws_s166_t_40960_s83 = memref.alloc() : memref<40960xf32>
    %s166 = memref.alloc() : memref<2560xf32>
    %s167 = memref.alloc() : memref<2560xf32>
    %s168 = memref.alloc() : memref<2560xf32>
    %s171 = memref.alloc() : memref<2560xf32>
    %s172 = memref.alloc() : memref<7680xf32>
    %s173 = memref.alloc() : memref<7680xf32>
    %s174 = memref.alloc() : memref<7680xf32>
    %s175 = memref.alloc() : memref<2560xf32>
    %s176 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_a_2560_s93 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_b_2560_s93 = memref.alloc() : memref<2560xf32>
    %s177 = memref.alloc() : memref<160xf32>
    %s178 = memref.alloc() : memref<160xf32>
    %ws_bmm_pack_b_2560_s96 = memref.alloc() : memref<2560xf32>
    %s179 = memref.alloc() : memref<2560xf32>
    %s180 = memref.alloc() : memref<2560xf32>
    %ws_s181_t_40960_s98 = memref.alloc() : memref<40960xf32>
    %s181 = memref.alloc() : memref<2560xf32>
    %s182 = memref.alloc() : memref<2560xf32>
    %s183 = memref.alloc() : memref<2560xf32>
    %ws_s186_t_81920_s102 = memref.alloc() : memref<81920xf32>
    %s187 = memref.alloc() : memref<10240xf32>
    %ws_s188_t_40960_s104 = memref.alloc() : memref<40960xf32>
    %s188 = memref.alloc() : memref<2560xf32>
    %s189 = memref.alloc() : memref<2560xf32>
    %s190 = memref.alloc() : memref<2560xf32>
    %s193 = memref.alloc() : memref<2560xf32>
    %s194 = memref.alloc() : memref<7680xf32>
    %s195 = memref.alloc() : memref<7680xf32>
    %s196 = memref.alloc() : memref<7680xf32>
    %s197 = memref.alloc() : memref<2560xf32>
    %s198 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_a_2560_s114 = memref.alloc() : memref<2560xf32>
    %ws_bmm_pack_b_2560_s114 = memref.alloc() : memref<2560xf32>
    %s199 = memref.alloc() : memref<160xf32>
    %s200 = memref.alloc() : memref<160xf32>
    %ws_bmm_pack_b_2560_s117 = memref.alloc() : memref<2560xf32>
    %s201 = memref.alloc() : memref<2560xf32>
    %s202 = memref.alloc() : memref<2560xf32>
    %ws_s203_t_40960_s119 = memref.alloc() : memref<40960xf32>
    %s203 = memref.alloc() : memref<2560xf32>
    %s204 = memref.alloc() : memref<2560xf32>
    %s205 = memref.alloc() : memref<2560xf32>
    %ws_s208_t_81920_s123 = memref.alloc() : memref<81920xf32>
    %s209 = memref.alloc() : memref<10240xf32>
    %ws_s210_t_40960_s125 = memref.alloc() : memref<40960xf32>
    %s210 = memref.alloc() : memref<2560xf32>
    %s211 = memref.alloc() : memref<2560xf32>
    %s212 = memref.alloc() : memref<2560xf32>
    %sv_s86_0 = memref.subview %s86[%c0][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s86_2560 = memref.subview %s86[%c2560][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s86_5120 = memref.subview %s86[%c5120][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s108_0 = memref.subview %s108[%c0][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s108_2560 = memref.subview %s108[%c2560][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s108_5120 = memref.subview %s108[%c5120][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s130_0 = memref.subview %s130[%c0][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s130_2560 = memref.subview %s130[%c2560][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s130_5120 = memref.subview %s130[%c5120][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s152_0 = memref.subview %s152[%c0][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s152_2560 = memref.subview %s152[%c2560][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s152_5120 = memref.subview %s152[%c5120][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s174_0 = memref.subview %s174[%c0][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s174_2560 = memref.subview %s174[%c2560][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s174_5120 = memref.subview %s174[%c5120][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s196_0 = memref.subview %s196[%c0][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s196_2560 = memref.subview %s196[%c2560][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s196_5120 = memref.subview %s196[%c5120][2560][1] : memref<7680xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s212_0 = memref.subview %s212[%c0][2432][1] : memref<2560xf32> to memref<2432xf32, strided<[1], offset: ?>>
    %cast_s87 = memref.cast %s87 : memref<2560xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %cast_s109 = memref.cast %s109 : memref<2560xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %cast_s131 = memref.cast %s131 : memref<2560xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %cast_s153 = memref.cast %s153 : memref<2560xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %cast_s175 = memref.cast %s175 : memref<2560xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %cast_s197 = memref.cast %s197 : memref<2560xf32> to memref<2560xf32, strided<[1], offset: ?>>
    func.call @conv_im2col(%s79, %ws_conv_col_30720_s0, %c30720) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_30720_s0, %s1, %ws_conv_part_81920_s0, %c640, %c128, %c48) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<30720xf32>, memref<6144xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_81920_s0, %s80, %s2, %c81920) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<81920xf32>, memref<81920xf32>, memref<128xf32>, index) -> ()
    func.call @split_partials_0(%s3, %s80, %ws_s81_t_40960_s1, %c4096, %c10, %c256) {kcert.stage = "s1_archived_gemm_splitk_t_0"} : (memref<1048576xf32>, memref<81920xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t(%ws_s81_t_40960_s1, %s81, %s4, %c10) {kcert.stage = "s1_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<1280xf32>, memref<128xf32>, index) -> ()
    func.call @cat(%s0, %s81, %s82, %c2560) {kcert.stage = "s2_archived_cat"} : (memref<128xf32>, memref<1280xf32>, memref<2560xf32>, index) -> ()
    func.call @tensor_op(%s82, %s83, %c2560) {kcert.stage = "s3_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm(%s83, %s5, %s84, %c20, %c384, %c128) {kcert.stage = "s4_archived_bmm_lanes"} : (memref<2560xf32>, memref<49152xf32>, memref<7680xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s84, %s6, %s85, %c7680) {kcert.stage = "s5_archived_elementwise"} : (memref<7680xf32>, memref<384xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_1(%s85, %s86, %c7680) {kcert.stage = "s6_archived_elementwise"} : (memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s86_0, %s87, %c2560) {kcert.stage = "s7_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s86_2560, %s88, %c2560) {kcert.stage = "s8_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s87, %ws_bmm_pack_a_2560_s9, %c2560) {kcert.stage = "s9_archived_bmm_lanes_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_4(%s88, %ws_bmm_pack_b_2560_s9, %c2560) {kcert.stage = "s9_archived_bmm_lanes_1"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_2560_s9, %ws_bmm_pack_b_2560_s9, %s89, %c80, %c2, %c32) {kcert.stage = "s9_archived_bmm_lanes_2"} : (memref<2560xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @softmax_row(%s89, %s90, %c80) {kcert.stage = "s10_archived_softmax_row"} : (memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s86_5120, %ws_bmm_pack_b_2560_s12, %c2560) {kcert.stage = "s12_archived_bmm_folds_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_1(%s90, %ws_bmm_pack_b_2560_s12, %s91, %c80, %c32, %c2) {kcert.stage = "s12_archived_bmm_folds_1"} : (memref<160xf32>, memref<2560xf32>, memref<2560xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s91, %s92, %c2560) {kcert.stage = "s13_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_1(%s7, %s92, %ws_s93_t_40960_s14, %c2048, %c20, %c8) {kcert.stage = "s14_archived_gemm_splitk_t_0"} : (memref<16384xf32>, memref<2560xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s93_t_40960_s14, %s93, %s8, %c20) {kcert.stage = "s14_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_6(%s82, %s93, %s94, %c2560) {kcert.stage = "s15_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row(%s94, %s13, %s14, %s95, %c20) {kcert.stage = "s16_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_2(%s9, %s95, %ws_s98_t_81920_s18, %c4096, %c20, %c16) {kcert.stage = "s18_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<2560xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @split_reduce_t_1(%ws_s98_t_81920_s18, %s99, %s10, %c20) {kcert.stage = "s18_archived_gemm_splitk_t_1"} : (memref<81920xf32>, memref<10240xf32>, memref<512xf32>, index) -> ()
    func.call @split_partials_3(%s11, %s99, %ws_s100_t_40960_s20, %c2048, %c20, %c32) {kcert.stage = "s20_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<10240xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s100_t_40960_s20, %s100, %s12, %c20) {kcert.stage = "s20_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_7(%s95, %s100, %s101, %c2560) {kcert.stage = "s21_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row(%s101, %s15, %s16, %s102, %c20) {kcert.stage = "s22_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @tensor_op(%s102, %s105, %c2560) {kcert.stage = "s24_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm(%s105, %s17, %s106, %c20, %c384, %c128) {kcert.stage = "s25_archived_bmm_lanes"} : (memref<2560xf32>, memref<49152xf32>, memref<7680xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s106, %s18, %s107, %c7680) {kcert.stage = "s26_archived_elementwise"} : (memref<7680xf32>, memref<384xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_1(%s107, %s108, %c7680) {kcert.stage = "s27_archived_elementwise"} : (memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s108_0, %s109, %c2560) {kcert.stage = "s28_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s108_2560, %s110, %c2560) {kcert.stage = "s29_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s109, %ws_bmm_pack_a_2560_s30, %c2560) {kcert.stage = "s30_archived_bmm_lanes_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_4(%s110, %ws_bmm_pack_b_2560_s30, %c2560) {kcert.stage = "s30_archived_bmm_lanes_1"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_2560_s30, %ws_bmm_pack_b_2560_s30, %s111, %c80, %c2, %c32) {kcert.stage = "s30_archived_bmm_lanes_2"} : (memref<2560xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @softmax_row(%s111, %s112, %c80) {kcert.stage = "s31_archived_softmax_row"} : (memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s108_5120, %ws_bmm_pack_b_2560_s33, %c2560) {kcert.stage = "s33_archived_bmm_folds_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_1(%s112, %ws_bmm_pack_b_2560_s33, %s113, %c80, %c32, %c2) {kcert.stage = "s33_archived_bmm_folds_1"} : (memref<160xf32>, memref<2560xf32>, memref<2560xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s113, %s114, %c2560) {kcert.stage = "s34_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_1(%s19, %s114, %ws_s115_t_40960_s35, %c2048, %c20, %c8) {kcert.stage = "s35_archived_gemm_splitk_t_0"} : (memref<16384xf32>, memref<2560xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s115_t_40960_s35, %s115, %s20, %c20) {kcert.stage = "s35_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_6(%s102, %s115, %s116, %c2560) {kcert.stage = "s36_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row_0(%s116, %s25, %s26, %s117, %c20) {kcert.stage = "s37_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_2(%s21, %s117, %ws_s120_t_81920_s39, %c4096, %c20, %c16) {kcert.stage = "s39_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<2560xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @split_reduce_t_1(%ws_s120_t_81920_s39, %s121, %s22, %c20) {kcert.stage = "s39_archived_gemm_splitk_t_1"} : (memref<81920xf32>, memref<10240xf32>, memref<512xf32>, index) -> ()
    func.call @split_partials_3(%s23, %s121, %ws_s122_t_40960_s41, %c2048, %c20, %c32) {kcert.stage = "s41_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<10240xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s122_t_40960_s41, %s122, %s24, %c20) {kcert.stage = "s41_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_7(%s117, %s122, %s123, %c2560) {kcert.stage = "s42_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row_1(%s123, %s27, %s28, %s124, %c20) {kcert.stage = "s43_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @tensor_op(%s124, %s127, %c2560) {kcert.stage = "s45_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm(%s127, %s29, %s128, %c20, %c384, %c128) {kcert.stage = "s46_archived_bmm_lanes"} : (memref<2560xf32>, memref<49152xf32>, memref<7680xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s128, %s30, %s129, %c7680) {kcert.stage = "s47_archived_elementwise"} : (memref<7680xf32>, memref<384xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_1(%s129, %s130, %c7680) {kcert.stage = "s48_archived_elementwise"} : (memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s130_0, %s131, %c2560) {kcert.stage = "s49_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s130_2560, %s132, %c2560) {kcert.stage = "s50_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s131, %ws_bmm_pack_a_2560_s51, %c2560) {kcert.stage = "s51_archived_bmm_lanes_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_4(%s132, %ws_bmm_pack_b_2560_s51, %c2560) {kcert.stage = "s51_archived_bmm_lanes_1"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_2560_s51, %ws_bmm_pack_b_2560_s51, %s133, %c80, %c2, %c32) {kcert.stage = "s51_archived_bmm_lanes_2"} : (memref<2560xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @softmax_row(%s133, %s134, %c80) {kcert.stage = "s52_archived_softmax_row"} : (memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s130_5120, %ws_bmm_pack_b_2560_s54, %c2560) {kcert.stage = "s54_archived_bmm_folds_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_1(%s134, %ws_bmm_pack_b_2560_s54, %s135, %c80, %c32, %c2) {kcert.stage = "s54_archived_bmm_folds_1"} : (memref<160xf32>, memref<2560xf32>, memref<2560xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s135, %s136, %c2560) {kcert.stage = "s55_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_1(%s31, %s136, %ws_s137_t_40960_s56, %c2048, %c20, %c8) {kcert.stage = "s56_archived_gemm_splitk_t_0"} : (memref<16384xf32>, memref<2560xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s137_t_40960_s56, %s137, %s32, %c20) {kcert.stage = "s56_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_6(%s124, %s137, %s138, %c2560) {kcert.stage = "s57_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row(%s138, %s37, %s38, %s139, %c20) {kcert.stage = "s58_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_2(%s33, %s139, %ws_s142_t_81920_s60, %c4096, %c20, %c16) {kcert.stage = "s60_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<2560xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @split_reduce_t_1(%ws_s142_t_81920_s60, %s143, %s34, %c20) {kcert.stage = "s60_archived_gemm_splitk_t_1"} : (memref<81920xf32>, memref<10240xf32>, memref<512xf32>, index) -> ()
    func.call @split_partials_3(%s35, %s143, %ws_s144_t_40960_s62, %c2048, %c20, %c32) {kcert.stage = "s62_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<10240xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s144_t_40960_s62, %s144, %s36, %c20) {kcert.stage = "s62_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_7(%s139, %s144, %s145, %c2560) {kcert.stage = "s63_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row_0(%s145, %s39, %s40, %s146, %c20) {kcert.stage = "s64_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @tensor_op(%s146, %s149, %c2560) {kcert.stage = "s66_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm(%s149, %s41, %s150, %c20, %c384, %c128) {kcert.stage = "s67_archived_bmm_lanes"} : (memref<2560xf32>, memref<49152xf32>, memref<7680xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s150, %s42, %s151, %c7680) {kcert.stage = "s68_archived_elementwise"} : (memref<7680xf32>, memref<384xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_1(%s151, %s152, %c7680) {kcert.stage = "s69_archived_elementwise"} : (memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s152_0, %s153, %c2560) {kcert.stage = "s70_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s152_2560, %s154, %c2560) {kcert.stage = "s71_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s153, %ws_bmm_pack_a_2560_s72, %c2560) {kcert.stage = "s72_archived_bmm_lanes_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_4(%s154, %ws_bmm_pack_b_2560_s72, %c2560) {kcert.stage = "s72_archived_bmm_lanes_1"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_2560_s72, %ws_bmm_pack_b_2560_s72, %s155, %c80, %c2, %c32) {kcert.stage = "s72_archived_bmm_lanes_2"} : (memref<2560xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @softmax_row_0(%s155, %s156, %c80) {kcert.stage = "s73_archived_softmax_row"} : (memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s152_5120, %ws_bmm_pack_b_2560_s75, %c2560) {kcert.stage = "s75_archived_bmm_folds_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_1(%s156, %ws_bmm_pack_b_2560_s75, %s157, %c80, %c32, %c2) {kcert.stage = "s75_archived_bmm_folds_1"} : (memref<160xf32>, memref<2560xf32>, memref<2560xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s157, %s158, %c2560) {kcert.stage = "s76_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_1(%s43, %s158, %ws_s159_t_40960_s77, %c2048, %c20, %c8) {kcert.stage = "s77_archived_gemm_splitk_t_0"} : (memref<16384xf32>, memref<2560xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s159_t_40960_s77, %s159, %s44, %c20) {kcert.stage = "s77_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_6(%s146, %s159, %s160, %c2560) {kcert.stage = "s78_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row(%s160, %s49, %s50, %s161, %c20) {kcert.stage = "s79_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_2(%s45, %s161, %ws_s164_t_81920_s81, %c4096, %c20, %c16) {kcert.stage = "s81_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<2560xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @split_reduce_t_1(%ws_s164_t_81920_s81, %s165, %s46, %c20) {kcert.stage = "s81_archived_gemm_splitk_t_1"} : (memref<81920xf32>, memref<10240xf32>, memref<512xf32>, index) -> ()
    func.call @split_partials_3(%s47, %s165, %ws_s166_t_40960_s83, %c2048, %c20, %c32) {kcert.stage = "s83_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<10240xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s166_t_40960_s83, %s166, %s48, %c20) {kcert.stage = "s83_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_7(%s161, %s166, %s167, %c2560) {kcert.stage = "s84_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row_0(%s167, %s51, %s52, %s168, %c20) {kcert.stage = "s85_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @tensor_op(%s168, %s171, %c2560) {kcert.stage = "s87_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm(%s171, %s53, %s172, %c20, %c384, %c128) {kcert.stage = "s88_archived_bmm_lanes"} : (memref<2560xf32>, memref<49152xf32>, memref<7680xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s172, %s54, %s173, %c7680) {kcert.stage = "s89_archived_elementwise"} : (memref<7680xf32>, memref<384xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_1(%s173, %s174, %c7680) {kcert.stage = "s90_archived_elementwise"} : (memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s174_0, %s175, %c2560) {kcert.stage = "s91_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s174_2560, %s176, %c2560) {kcert.stage = "s92_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s175, %ws_bmm_pack_a_2560_s93, %c2560) {kcert.stage = "s93_archived_bmm_lanes_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_4(%s176, %ws_bmm_pack_b_2560_s93, %c2560) {kcert.stage = "s93_archived_bmm_lanes_1"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_2560_s93, %ws_bmm_pack_b_2560_s93, %s177, %c80, %c2, %c32) {kcert.stage = "s93_archived_bmm_lanes_2"} : (memref<2560xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @softmax_row_1(%s177, %s178, %c80) {kcert.stage = "s94_archived_softmax_row"} : (memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s174_5120, %ws_bmm_pack_b_2560_s96, %c2560) {kcert.stage = "s96_archived_bmm_folds_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_1(%s178, %ws_bmm_pack_b_2560_s96, %s179, %c80, %c32, %c2) {kcert.stage = "s96_archived_bmm_folds_1"} : (memref<160xf32>, memref<2560xf32>, memref<2560xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s179, %s180, %c2560) {kcert.stage = "s97_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_1(%s55, %s180, %ws_s181_t_40960_s98, %c2048, %c20, %c8) {kcert.stage = "s98_archived_gemm_splitk_t_0"} : (memref<16384xf32>, memref<2560xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s181_t_40960_s98, %s181, %s56, %c20) {kcert.stage = "s98_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_6(%s168, %s181, %s182, %c2560) {kcert.stage = "s99_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row_1(%s182, %s61, %s62, %s183, %c20) {kcert.stage = "s100_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_2(%s57, %s183, %ws_s186_t_81920_s102, %c4096, %c20, %c16) {kcert.stage = "s102_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<2560xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @split_reduce_t_1(%ws_s186_t_81920_s102, %s187, %s58, %c20) {kcert.stage = "s102_archived_gemm_splitk_t_1"} : (memref<81920xf32>, memref<10240xf32>, memref<512xf32>, index) -> ()
    func.call @split_partials_3(%s59, %s187, %ws_s188_t_40960_s104, %c2048, %c20, %c32) {kcert.stage = "s104_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<10240xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s188_t_40960_s104, %s188, %s60, %c20) {kcert.stage = "s104_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_7(%s183, %s188, %s189, %c2560) {kcert.stage = "s105_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row(%s189, %s63, %s64, %s190, %c20) {kcert.stage = "s106_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @tensor_op(%s190, %s193, %c2560) {kcert.stage = "s108_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm(%s193, %s65, %s194, %c20, %c384, %c128) {kcert.stage = "s109_archived_bmm_lanes"} : (memref<2560xf32>, memref<49152xf32>, memref<7680xf32>, index, index, index) -> ()
    func.call @tensor_op_0(%s194, %s66, %s195, %c7680) {kcert.stage = "s110_archived_elementwise"} : (memref<7680xf32>, memref<384xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_1(%s195, %s196, %c7680) {kcert.stage = "s111_archived_elementwise"} : (memref<7680xf32>, memref<7680xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s196_0, %s197, %c2560) {kcert.stage = "s112_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s196_2560, %s198, %c2560) {kcert.stage = "s113_archived_elementwise"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s197, %ws_bmm_pack_a_2560_s114, %c2560) {kcert.stage = "s114_archived_bmm_lanes_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_4(%s198, %ws_bmm_pack_b_2560_s114, %c2560) {kcert.stage = "s114_archived_bmm_lanes_1"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_2560_s114, %ws_bmm_pack_b_2560_s114, %s199, %c80, %c2, %c32) {kcert.stage = "s114_archived_bmm_lanes_2"} : (memref<2560xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @softmax_row(%s199, %s200, %c80) {kcert.stage = "s115_archived_softmax_row"} : (memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s196_5120, %ws_bmm_pack_b_2560_s117, %c2560) {kcert.stage = "s117_archived_bmm_folds_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @l3_bmm_1(%s200, %ws_bmm_pack_b_2560_s117, %s201, %c80, %c32, %c2) {kcert.stage = "s117_archived_bmm_folds_1"} : (memref<160xf32>, memref<2560xf32>, memref<2560xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s201, %s202, %c2560) {kcert.stage = "s118_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_1(%s67, %s202, %ws_s203_t_40960_s119, %c2048, %c20, %c8) {kcert.stage = "s119_archived_gemm_splitk_t_0"} : (memref<16384xf32>, memref<2560xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s203_t_40960_s119, %s203, %s68, %c20) {kcert.stage = "s119_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_6(%s190, %s203, %s204, %c2560) {kcert.stage = "s120_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row(%s204, %s73, %s74, %s205, %c20) {kcert.stage = "s121_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @split_partials_2(%s69, %s205, %ws_s208_t_81920_s123, %c4096, %c20, %c16) {kcert.stage = "s123_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<2560xf32>, memref<81920xf32>, index, index, index) -> ()
    func.call @split_reduce_t_1(%ws_s208_t_81920_s123, %s209, %s70, %c20) {kcert.stage = "s123_archived_gemm_splitk_t_1"} : (memref<81920xf32>, memref<10240xf32>, memref<512xf32>, index) -> ()
    func.call @split_partials_3(%s71, %s209, %ws_s210_t_40960_s125, %c2048, %c20, %c32) {kcert.stage = "s125_archived_gemm_splitk_t_0"} : (memref<65536xf32>, memref<10240xf32>, memref<40960xf32>, index, index, index) -> ()
    func.call @split_reduce_t_0(%ws_s210_t_40960_s125, %s210, %s72, %c20) {kcert.stage = "s125_archived_gemm_splitk_t_1"} : (memref<40960xf32>, memref<2560xf32>, memref<128xf32>, index) -> ()
    func.call @tensor_op_7(%s205, %s210, %s211, %c2560) {kcert.stage = "s126_archived_elementwise"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, index) -> ()
    func.call @layernorm_row_1(%s211, %s75, %s76, %s212, %c20) {kcert.stage = "s127_archived_layernorm_row"} : (memref<2560xf32>, memref<128xf32>, memref<128xf32>, memref<2560xf32>, index) -> ()
    func.call @l3_addmm(%sv_s212_0, %s77, %s215, %s78, %c10, %c1000, %c128) {kcert.stage = "s129_addmm"} : (memref<2432xf32, strided<[1], offset: ?>>, memref<128000xf32>, memref<10000xf32>, memref<1000xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<30720xf32>, %output: memref<30720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c48 = arith.constant 48 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c4 = arith.constant 4 : index
    %c3072 = arith.constant 3072 : index
    %c1024 = arith.constant 1024 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c48 : index
      %bp = arith.divui %i, %c48 : index
      %b = arith.divui %bp, %c64 : index
      %p = arith.remui %bp, %c64 : index
      %oh = arith.divui %p, %c8 : index
      %ow = arith.remui %p, %c8 : index
      %icl = arith.divui %k, %c16 : index
      %tap = arith.remui %k, %c16 : index
      %kh = arith.divui %tap, %c4 : index
      %kw = arith.remui %tap, %c4 : index
      %so_h = arith.muli %oh, %c4 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c4 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c3072 : index
      %chan = arith.muli %icl, %c1024 : index
      %rowo = arith.muli %pc_h, %c32 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<30720xf32>
      memref.store %xl, %output[%i] : memref<30720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<30720xf32>, %b: memref<6144xf32>, %c: memref<81920xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 48 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 48 : index
    %rb = arith.constant 640 : index
    %sb = arith.constant 48 : index
    %sa = arith.constant 48 : index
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
          %av = memref.load %a[%a_index] : memref<30720xf32>
          %bv = memref.load %b[%b_index] : memref<6144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<81920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<81920xf32>, %out: memref<81920xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c64 : index
      %r = arith.divui %i, %c64 : index
      %channel = arith.remui %r, %c128 : index
      %b = arith.divui %r, %c128 : index
      %bp0 = arith.muli %b, %c64 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c128 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<81920xf32>
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %out[%i] : memref<81920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<1048576xf32>, %b: memref<81920xf32>, %c: memref<40960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 10 : index
    %pb = arith.constant 8192 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 256 : index
    %sa = arith.constant 256 : index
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
          %bv = memref.load %b[%b_index] : memref<81920xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<40960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_t(%w: memref<40960xf32>, %out: memref<1280xf32>, %bias: memref<128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 32 : index
    %n = arith.constant 128 : index
    %m = arith.constant 10 : index
    %slice_pitch = arith.constant 1280 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %cm = arith.muli %column, %m : index
        %ws_base = arith.addi %cm, %row : index
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %index = arith.addi %ws_base, %offset : index
          %x = memref.load %w[%index] : memref<40960xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<128xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<1280xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat(%in_0: memref<128xf32>, %in_1: memref<1280xf32>, %output: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c256 : index
      %cr = arith.divui %i, %c128 : index
      %c = arith.remui %cr, %c2 : index
      %r = arith.remui %i, %c128 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1 : index
      %cb0 = arith.muli %lc0, %c128 : index
      %ab0 = arith.addi %cb0, %zero : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<128xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1 : index
      %cb1 = arith.muli %lc1, %c128 : index
      %qb1 = arith.muli %q, %c128 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<1280xf32>
      %lt0 = arith.cmpi ult, %c, %c1 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<2560xf32>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c10 = arith.constant 10 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c128 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c10 : index
      %a0_t1 = arith.muli %a0_c1, %c256 : index
      %a0_q0 = arith.divui %i, %c1280 : index
      %a0_c0 = arith.remui %a0_q0, %c2 : index
      %a0_t0 = arith.muli %a0_c0, %c128 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<2560xf32>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<2560xf32>, %b: memref<49152xf32>, %c: memref<7680xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 384 : index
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
          %av = memref.load %a[%a_index] : memref<2560xf32>
          %bv = memref.load %b[%b_index] : memref<49152xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<7680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<7680xf32>, %buf1: memref<384xf32>, %buf2: memref<7680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<7680xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c384 : index
      %a1_t2 = arith.muli %a1_c2, %c1 : index
      %x1 = memref.load %buf1[%a1_t2] : memref<384xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<7680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<7680xf32>, %buf1: memref<7680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c10 = arith.constant 10 : index
    %c128 = arith.constant 128 : index
    %c384 = arith.constant 384 : index
    %c1280 = arith.constant 1280 : index
    %c2560 = arith.constant 2560 : index
    %c3840 = arith.constant 3840 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c128 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c128 : index
      %a0_c2 = arith.remui %a0_q2, %c10 : index
      %a0_t2 = arith.muli %a0_c2, %c384 : index
      %a0_q1 = arith.divui %i, %c1280 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c3840 : index
      %a0_q0 = arith.divui %i, %c2560 : index
      %a0_c0 = arith.remui %a0_q0, %c3 : index
      %a0_t0 = arith.muli %a0_c0, %c128 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<7680xf32>
      memref.store %x0, %buf1[%i] : memref<7680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<2560xf32, strided<[1], offset: ?>>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3ED744FD : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32, strided<[1], offset: ?>>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<2560xf32, strided<[1], offset: ?>>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c64 = arith.constant 64 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c32 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c1280 : index
      %a0_q0 = arith.divui %i, %c64 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<2560xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<2560xf32>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c32 = arith.constant 32 : index
    %c40 = arith.constant 40 : index
    %c64 = arith.constant 64 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c1280 : index
      %a0_q1 = arith.divui %i, %c2 : index
      %a0_c1 = arith.remui %a0_q1, %c32 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c64 : index
      %a0_c0 = arith.remui %a0_q0, %c40 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<2560xf32>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_0(%a: memref<2560xf32>, %b: memref<2560xf32>, %c: memref<160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 2 : index
    %rb = arith.constant 2 : index
    %sb = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<2560xf32>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row(%x: memref<160xf32>, %y: memref<160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 2 : index
    %steps = arith.constant 1 : index
    %step_pitch = arith.constant 2 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity) -> (f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<160xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<160xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          scf.yield %np0_0, %np1_0 : f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m1, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m1, %m1 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m1, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m1, %ormt0_0 : f32
        %s0, %s1 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero) -> (f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<160xf32>
          %dq0_0 = arith.subf %vq0_0, %mt0_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<160xf32>
          %dq1_0 = arith.subf %vq1_0, %mt0_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          scf.yield %nq0_0, %nq1_0 : f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s1 : f32
        %inverse = arith.divf %unit, %st0_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<160xf32>
        %difference = arith.subf %xv, %mt0_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %mt0_0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %mt0_0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<160xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @l3_bmm_1(%a: memref<160xf32>, %b: memref<2560xf32>, %c: memref<2560xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2 : index
    %n = arith.constant 32 : index
    %rb = arith.constant 2 : index
    %sb = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<160xf32>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<2560xf32>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c10 = arith.constant 10 : index
    %c32 = arith.constant 32 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c32 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c32 : index
      %a0_c2 = arith.remui %a0_q2, %c4 : index
      %a0_t2 = arith.muli %a0_c2, %c64 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c10 : index
      %a0_t1 = arith.muli %a0_c1, %c256 : index
      %a0_q0 = arith.divui %i, %c1280 : index
      %a0_c0 = arith.remui %a0_q0, %c2 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<2560xf32>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<16384xf32>, %b: memref<2560xf32>, %c: memref<40960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 20 : index
    %pb = arith.constant 128 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 8 : index
    %sa = arith.constant 8 : index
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
          %av = memref.load %a[%a_index] : memref<16384xf32>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<40960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_t_0(%w: memref<40960xf32>, %out: memref<2560xf32>, %bias: memref<128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 16 : index
    %n = arith.constant 128 : index
    %m = arith.constant 20 : index
    %slice_pitch = arith.constant 2560 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %cm = arith.muli %column, %m : index
        %ws_base = arith.addi %cm, %row : index
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %index = arith.addi %ws_base, %offset : index
          %x = memref.load %w[%index] : memref<40960xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<128xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<2560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<2560xf32>, %buf1: memref<2560xf32>, %buf2: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c10 = arith.constant 10 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c1280 = arith.constant 1280 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c128 : index
      %a1_t2 = arith.muli %a1_c2, %c1 : index
      %a1_q1 = arith.divui %i, %c128 : index
      %a1_c1 = arith.remui %a1_q1, %c2 : index
      %a1_t1 = arith.muli %a1_c1, %c1280 : index
      %a1_q0 = arith.divui %i, %c256 : index
      %a1_c0 = arith.remui %a1_q0, %c10 : index
      %a1_t0 = arith.muli %a1_c0, %c128 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<2560xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @layernorm_row(%x: memref<2560xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %y: memref<2560xf32>, %rows: index) {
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
        %anchor = memref.load %x[%anchor_index] : memref<2560xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<2560xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<2560xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<2560xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<2560xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<2560xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<2560xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<2560xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<2560xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<2560xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<2560xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<2560xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<2560xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<2560xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<2560xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<2560xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<2560xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<2560xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<2560xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<2560xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<2560xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<2560xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<2560xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<2560xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<2560xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<2560xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<2560xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<2560xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<2560xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<2560xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<2560xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<2560xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<2560xf32>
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
          %qvalue0 = memref.load %x[%qindex0] : memref<2560xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<2560xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<2560xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<2560xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<2560xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<2560xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<2560xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<2560xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<2560xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<2560xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<2560xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<2560xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<2560xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<2560xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<2560xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<2560xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<2560xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<2560xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<2560xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<2560xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<2560xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<2560xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<2560xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<2560xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<2560xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<2560xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<2560xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<2560xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<2560xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<2560xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<2560xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<2560xf32>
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
        %value = memref.load %x[%index] : memref<2560xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<128xf32>
        %bias = memref.load %beta[%column] : memref<128xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<2560xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @split_partials_2(%a: memref<65536xf32>, %b: memref<2560xf32>, %c: memref<81920xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 20 : index
    %pb = arith.constant 128 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 16 : index
    %sa = arith.constant 16 : index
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<81920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_t_1(%w: memref<81920xf32>, %out: memref<10240xf32>, %bias: memref<512xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 8 : index
    %n = arith.constant 512 : index
    %m = arith.constant 20 : index
    %slice_pitch = arith.constant 10240 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %cm = arith.muli %column, %m : index
        %ws_base = arith.addi %cm, %row : index
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %index = arith.addi %ws_base, %offset : index
          %x = memref.load %w[%index] : memref<81920xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<512xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %p1 = arith.cmpf ole, %t0, %f0 : f32
        %t1 = arith.select %p1, %f0, %t0 : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t1, %out[%out_index] : memref<10240xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_3(%a: memref<65536xf32>, %b: memref<10240xf32>, %c: memref<40960xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 20 : index
    %pb = arith.constant 512 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 32 : index
    %sa = arith.constant 32 : index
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
          %bv = memref.load %b[%b_index] : memref<10240xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<40960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<2560xf32>, %buf1: memref<2560xf32>, %buf2: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32>
      %x1 = memref.load %buf1[%i] : memref<2560xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @layernorm_row_0(%x: memref<2560xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %y: memref<2560xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 128 : index
    %steps = arith.constant 8 : index
    %step_pitch = arith.constant 16 : index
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
    %width_word = arith.constant 0x43000000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<2560xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<2560xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<2560xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<2560xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<2560xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<2560xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<2560xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<2560xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<2560xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<2560xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<2560xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<2560xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<2560xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<2560xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<2560xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<2560xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<2560xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult8 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult9 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult10 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult11 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult12 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult13 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult14 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult15 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_4 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_5 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_6 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_7 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_2 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_3 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_1 : f32
        %mean_delta = arith.divf %sumtree3_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<2560xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<2560xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<2560xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<2560xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<2560xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<2560xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<2560xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<2560xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<2560xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<2560xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<2560xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<2560xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<2560xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<2560xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<2560xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<2560xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult8 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult9 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult10 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult11 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult12 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult13 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult14 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult15 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_4 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_5 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_6 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_7 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_2 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_3 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_1 : f32
        %variance = arith.divf %sqtree3_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<2560xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<128xf32>
        %bias = memref.load %beta[%column] : memref<128xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<2560xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @layernorm_row_1(%x: memref<2560xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %y: memref<2560xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 128 : index
    %steps = arith.constant 16 : index
    %step_pitch = arith.constant 8 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %width_word = arith.constant 0x43000000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<2560xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<2560xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<2560xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<2560xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<2560xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<2560xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<2560xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<2560xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<2560xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7 : f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult4 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult5 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult6 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult7 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_2 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_3 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_1 : f32
        %mean_delta = arith.divf %sumtree2_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<2560xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<2560xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<2560xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<2560xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<2560xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<2560xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<2560xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<2560xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7 : f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult4 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult5 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult6 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult7 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_2 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_3 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_1 : f32
        %variance = arith.divf %sqtree2_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<2560xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<128xf32>
        %bias = memref.load %beta[%column] : memref<128xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<2560xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_row_0(%x: memref<160xf32>, %y: memref<160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 2 : index
    %steps = arith.constant 2 : index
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
          %vp0_0 = memref.load %x[%ip0_0] : memref<160xf32>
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
          %vq0_0 = memref.load %x[%iq0_0] : memref<160xf32>
          %dq0_0 = arith.subf %vq0_0, %m0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          scf.yield %nq0_0 : f32
        } {kcert.id = "loop0.0.1"}
        %inverse = arith.divf %unit, %s0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<160xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %m0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %m0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<160xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_row_1(%x: memref<160xf32>, %y: memref<160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 2 : index
    %steps = arith.constant 2 : index
    %step_pitch = arith.constant 1 : index
    %col0 = arith.constant 0 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %s0 = scf.for %step = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %b0 = %positive_zero) -> (f32, f32) {
          %offset = arith.muli %step, %step_pitch : index
          %step_base = arith.addi %base, %offset : index
          %i0_0 = arith.addi %step_base, %col0 : index
          %v0_0 = memref.load %x[%i0_0] : memref<160xf32>
          %gt0_0 = arith.cmpf ogt, %v0_0, %a0 : f32
          %un0_0 = arith.cmpf uno, %v0_0, %v0_0 : f32
          %or0_0 = arith.select %gt0_0, %v0_0, %a0 : f32
          %an0 = arith.select %un0_0, %v0_0, %or0_0 : f32
          %same0 = arith.cmpf ole, %an0, %a0 : f32
          %rescale_argument0 = arith.subf %a0, %an0 : f32
          %rescale_exp0 = math.exp %rescale_argument0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %rescale0 = arith.select %same0, %unit, %rescale_exp0 : f32
          %r0 = arith.mulf %b0, %rescale0 : f32
          %lowest0_0 = arith.cmpf ole, %v0_0, %negative_infinity : f32
          %d0_0 = arith.subf %v0_0, %an0 : f32
          %e0_0 = math.exp %d0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t0_0 = arith.select %lowest0_0, %positive_zero, %e0_0 : f32
          %bn0 = arith.addf %r0, %t0_0 : f32
          scf.yield %an0, %bn0 : f32, f32
        } {kcert.id = "k"}
        %td0 = arith.subf %m0, %m0 : f32
        %te0 = math.exp %td0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %u0 = arith.mulf %s0, %te0 : f32
        %inverse = arith.divf %unit, %u0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<160xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %m0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %m0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm(%a: memref<2432xf32, strided<[1], offset: ?>>, %b: memref<128000xf32>, %c: memref<10000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 1000 : index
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
          %av = memref.load %a[%a_index] : memref<2432xf32, strided<[1], offset: ?>>
          %bv = memref.load %b[%b_index] : memref<128000xf32>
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
