module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s80: memref<301056xf32>, %s2: memref<393216xf32>, %s3: memref<512xf32>, %s1: memref<512xf32>, %s0: memref<100864xf32>, %s4: memref<786432xf32>, %s5: memref<1536xf32>, %s6: memref<262144xf32>, %s7: memref<512xf32>, %s12: memref<512xf32>, %s13: memref<512xf32>, %s8: memref<1048576xf32>, %s9: memref<2048xf32>, %s10: memref<1048576xf32>, %s11: memref<512xf32>, %s14: memref<512xf32>, %s15: memref<512xf32>, %s16: memref<786432xf32>, %s17: memref<1536xf32>, %s18: memref<262144xf32>, %s19: memref<512xf32>, %s24: memref<512xf32>, %s25: memref<512xf32>, %s20: memref<1048576xf32>, %s21: memref<2048xf32>, %s22: memref<1048576xf32>, %s23: memref<512xf32>, %s26: memref<512xf32>, %s27: memref<512xf32>, %s28: memref<786432xf32>, %s29: memref<1536xf32>, %s30: memref<262144xf32>, %s31: memref<512xf32>, %s36: memref<512xf32>, %s37: memref<512xf32>, %s32: memref<1048576xf32>, %s33: memref<2048xf32>, %s34: memref<1048576xf32>, %s35: memref<512xf32>, %s38: memref<512xf32>, %s39: memref<512xf32>, %s40: memref<786432xf32>, %s41: memref<1536xf32>, %s42: memref<262144xf32>, %s43: memref<512xf32>, %s48: memref<512xf32>, %s49: memref<512xf32>, %s44: memref<1048576xf32>, %s45: memref<2048xf32>, %s46: memref<1048576xf32>, %s47: memref<512xf32>, %s50: memref<512xf32>, %s51: memref<512xf32>, %s52: memref<786432xf32>, %s53: memref<1536xf32>, %s54: memref<262144xf32>, %s55: memref<512xf32>, %s60: memref<512xf32>, %s61: memref<512xf32>, %s56: memref<1048576xf32>, %s57: memref<2048xf32>, %s58: memref<1048576xf32>, %s59: memref<512xf32>, %s62: memref<512xf32>, %s63: memref<512xf32>, %s64: memref<786432xf32>, %s65: memref<1536xf32>, %s66: memref<262144xf32>, %s67: memref<512xf32>, %s72: memref<512xf32>, %s73: memref<512xf32>, %s68: memref<1048576xf32>, %s69: memref<2048xf32>, %s70: memref<1048576xf32>, %s71: memref<512xf32>, %s74: memref<512xf32>, %s75: memref<512xf32>, %s76: memref<1048576xf32>, %s77: memref<2048xf32>, %s78: memref<20480xf32>, %s206: memref<20xf32>, %s79: memref<10xf32>) {
    %c301056 = arith.constant 301056 : index
    %c1568 = arith.constant 1568 : index
    %c512 = arith.constant 512 : index
    %c192 = arith.constant 192 : index
    %c392 = arith.constant 392 : index
    %c201728 = arith.constant 201728 : index
    %c394 = arith.constant 394 : index
    %c1536 = arith.constant 1536 : index
    %c605184 = arith.constant 605184 : index
    %c0 = arith.constant 0 : index
    %c3152 = arith.constant 3152 : index
    %c2 = arith.constant 2 : index
    %c64 = arith.constant 64 : index
    %c403456 = arith.constant 403456 : index
    %c2048 = arith.constant 2048 : index
    %c1024 = arith.constant 1024 : index
    %c4096 = arith.constant 4096 : index
    %c8 = arith.constant 8 : index
    %c10 = arith.constant 10 : index
    %s81 = memref.alloc() : memref<301056xf32>
    %ws_s82_802816_s1 = memref.alloc() : memref<802816xf32>
    %s82 = memref.alloc() : memref<200704xf32>
    %s83 = memref.alloc() : memref<201728xf32>
    %s84 = memref.alloc() : memref<605184xf32>
    %s85 = memref.alloc() : memref<605184xf32>
    %s86 = memref.alloc() : memref<201728xf32>
    %s87 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_a_201728_s8 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_b_201728_s8 = memref.alloc() : memref<201728xf32>
    %s88 = memref.alloc() : memref<6304xf32>
    %s89 = memref.alloc() : memref<6304xf32>
    %ws_bmm_pack_b_201728_s11 = memref.alloc() : memref<201728xf32>
    %s90 = memref.alloc() : memref<201728xf32>
    %s91 = memref.alloc() : memref<201728xf32>
    %s92 = memref.alloc() : memref<201728xf32>
    %s93 = memref.alloc() : memref<201728xf32>
    %s94 = memref.alloc() : memref<201728xf32>
    %s98 = memref.alloc() : memref<806912xf32>
    %s99 = memref.alloc() : memref<201728xf32>
    %s100 = memref.alloc() : memref<201728xf32>
    %s101 = memref.alloc() : memref<201728xf32>
    %s104 = memref.alloc() : memref<605184xf32>
    %s105 = memref.alloc() : memref<605184xf32>
    %s106 = memref.alloc() : memref<201728xf32>
    %s107 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_a_201728_s27 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_b_201728_s27 = memref.alloc() : memref<201728xf32>
    %s108 = memref.alloc() : memref<6304xf32>
    %s109 = memref.alloc() : memref<6304xf32>
    %ws_bmm_pack_b_201728_s30 = memref.alloc() : memref<201728xf32>
    %s110 = memref.alloc() : memref<201728xf32>
    %s111 = memref.alloc() : memref<201728xf32>
    %s112 = memref.alloc() : memref<201728xf32>
    %s113 = memref.alloc() : memref<201728xf32>
    %s114 = memref.alloc() : memref<201728xf32>
    %s118 = memref.alloc() : memref<806912xf32>
    %s119 = memref.alloc() : memref<201728xf32>
    %s120 = memref.alloc() : memref<201728xf32>
    %s121 = memref.alloc() : memref<201728xf32>
    %s124 = memref.alloc() : memref<605184xf32>
    %s125 = memref.alloc() : memref<605184xf32>
    %s126 = memref.alloc() : memref<201728xf32>
    %s127 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_a_201728_s46 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_b_201728_s46 = memref.alloc() : memref<201728xf32>
    %s128 = memref.alloc() : memref<6304xf32>
    %s129 = memref.alloc() : memref<6304xf32>
    %ws_bmm_pack_b_201728_s49 = memref.alloc() : memref<201728xf32>
    %s130 = memref.alloc() : memref<201728xf32>
    %s131 = memref.alloc() : memref<201728xf32>
    %s132 = memref.alloc() : memref<201728xf32>
    %s133 = memref.alloc() : memref<201728xf32>
    %s134 = memref.alloc() : memref<201728xf32>
    %s138 = memref.alloc() : memref<806912xf32>
    %s139 = memref.alloc() : memref<201728xf32>
    %s140 = memref.alloc() : memref<201728xf32>
    %s141 = memref.alloc() : memref<201728xf32>
    %s144 = memref.alloc() : memref<605184xf32>
    %s145 = memref.alloc() : memref<605184xf32>
    %s146 = memref.alloc() : memref<201728xf32>
    %s147 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_a_201728_s65 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_b_201728_s65 = memref.alloc() : memref<201728xf32>
    %s148 = memref.alloc() : memref<6304xf32>
    %s149 = memref.alloc() : memref<6304xf32>
    %ws_bmm_pack_b_201728_s68 = memref.alloc() : memref<201728xf32>
    %s150 = memref.alloc() : memref<201728xf32>
    %s151 = memref.alloc() : memref<201728xf32>
    %s152 = memref.alloc() : memref<201728xf32>
    %s153 = memref.alloc() : memref<201728xf32>
    %s154 = memref.alloc() : memref<201728xf32>
    %s158 = memref.alloc() : memref<806912xf32>
    %s159 = memref.alloc() : memref<201728xf32>
    %s160 = memref.alloc() : memref<201728xf32>
    %s161 = memref.alloc() : memref<201728xf32>
    %s164 = memref.alloc() : memref<605184xf32>
    %s165 = memref.alloc() : memref<605184xf32>
    %s166 = memref.alloc() : memref<201728xf32>
    %s167 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_a_201728_s84 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_b_201728_s84 = memref.alloc() : memref<201728xf32>
    %s168 = memref.alloc() : memref<6304xf32>
    %s169 = memref.alloc() : memref<6304xf32>
    %ws_bmm_pack_b_201728_s87 = memref.alloc() : memref<201728xf32>
    %s170 = memref.alloc() : memref<201728xf32>
    %s171 = memref.alloc() : memref<201728xf32>
    %s172 = memref.alloc() : memref<201728xf32>
    %s173 = memref.alloc() : memref<201728xf32>
    %s174 = memref.alloc() : memref<201728xf32>
    %s178 = memref.alloc() : memref<806912xf32>
    %s179 = memref.alloc() : memref<201728xf32>
    %s180 = memref.alloc() : memref<201728xf32>
    %s181 = memref.alloc() : memref<201728xf32>
    %s184 = memref.alloc() : memref<605184xf32>
    %s185 = memref.alloc() : memref<605184xf32>
    %s186 = memref.alloc() : memref<201728xf32>
    %s187 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_a_201728_s103 = memref.alloc() : memref<201728xf32>
    %ws_bmm_pack_b_201728_s103 = memref.alloc() : memref<201728xf32>
    %s188 = memref.alloc() : memref<6304xf32>
    %s189 = memref.alloc() : memref<6304xf32>
    %ws_bmm_pack_b_201728_s106 = memref.alloc() : memref<201728xf32>
    %s190 = memref.alloc() : memref<201728xf32>
    %s191 = memref.alloc() : memref<201728xf32>
    %s192 = memref.alloc() : memref<201728xf32>
    %s193 = memref.alloc() : memref<201728xf32>
    %s194 = memref.alloc() : memref<201728xf32>
    %s198 = memref.alloc() : memref<806912xf32>
    %s199 = memref.alloc() : memref<201728xf32>
    %s200 = memref.alloc() : memref<201728xf32>
    %s201 = memref.alloc() : memref<201728xf32>
    %ws_gemm_pack_a_1024_s118 = memref.alloc() : memref<1024xf32>
    %ws_gemm_pad_a_4096_s118 = memref.alloc() : memref<4096xf32>
    %ws_gemm_pad_c_16384_s118 = memref.alloc() : memref<16384xf32>
    %s204 = memref.alloc() : memref<4096xf32>
    %s205 = memref.alloc() : memref<4096xf32>
    %sv_s85_0 = memref.subview %s85[%c0][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s85_201728 = memref.subview %s85[%c201728][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s85_403456 = memref.subview %s85[%c403456][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s105_0 = memref.subview %s105[%c0][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s105_201728 = memref.subview %s105[%c201728][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s105_403456 = memref.subview %s105[%c403456][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s125_0 = memref.subview %s125[%c0][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s125_201728 = memref.subview %s125[%c201728][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s125_403456 = memref.subview %s125[%c403456][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s145_0 = memref.subview %s145[%c0][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s145_201728 = memref.subview %s145[%c201728][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s145_403456 = memref.subview %s145[%c403456][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s165_0 = memref.subview %s165[%c0][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s165_201728 = memref.subview %s165[%c201728][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s165_403456 = memref.subview %s165[%c403456][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s185_0 = memref.subview %s185[%c0][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s185_201728 = memref.subview %s185[%c201728][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s185_403456 = memref.subview %s185[%c403456][201728][1] : memref<605184xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %sv_s201_0 = memref.subview %s201[%c0][101376][1] : memref<201728xf32> to memref<101376xf32, strided<[1], offset: ?>>
    %cast_s86 = memref.cast %s86 : memref<201728xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %cast_s106 = memref.cast %s106 : memref<201728xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %cast_s126 = memref.cast %s126 : memref<201728xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %cast_s146 = memref.cast %s146 : memref<201728xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %cast_s166 = memref.cast %s166 : memref<201728xf32> to memref<201728xf32, strided<[1], offset: ?>>
    %cast_s186 = memref.cast %s186 : memref<201728xf32> to memref<201728xf32, strided<[1], offset: ?>>
    func.call @tensor_op(%s80, %s81, %c301056) {kcert.stage = "s0_archived_elementwise"} : (memref<301056xf32>, memref<301056xf32>, index) -> ()
    func.call @split_partials(%s81, %s2, %ws_s82_802816_s1, %c1568, %c512, %c192) {kcert.stage = "s1_archived_gemm_splitk_0"} : (memref<301056xf32>, memref<393216xf32>, memref<802816xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s82_802816_s1, %s82, %s3, %c392) {kcert.stage = "s1_archived_gemm_splitk_1"} : (memref<802816xf32>, memref<200704xf32>, memref<512xf32>, index) -> ()
    func.call @cat(%s1, %s82, %s83, %c201728) {kcert.stage = "s2_archived_cat"} : (memref<512xf32>, memref<200704xf32>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_0(%s83, %s0, %c201728) {kcert.stage = "s3_archived_elementwise"} : (memref<201728xf32>, memref<100864xf32>, index) -> ()
    func.call @l3_addmm(%s83, %s4, %s84, %s5, %c394, %c1536, %c512) {kcert.stage = "s4_archived_gemm_tiles"} : (memref<201728xf32>, memref<786432xf32>, memref<605184xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s84, %s85, %c605184) {kcert.stage = "s5_archived_elementwise"} : (memref<605184xf32>, memref<605184xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s85_0, %s86, %c201728) {kcert.stage = "s6_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s85_201728, %s87, %c201728) {kcert.stage = "s7_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s86, %ws_bmm_pack_a_201728_s8, %c201728) {kcert.stage = "s8_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_4(%s87, %ws_bmm_pack_b_201728_s8, %c201728) {kcert.stage = "s8_archived_bmm_lanes_1"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm(%ws_bmm_pack_a_201728_s8, %ws_bmm_pack_b_201728_s8, %s88, %c3152, %c2, %c64) {kcert.stage = "s8_archived_bmm_lanes_2"} : (memref<201728xf32>, memref<201728xf32>, memref<6304xf32>, index, index, index) -> ()
    func.call @softmax_row(%s88, %s89, %c3152) {kcert.stage = "s9_archived_softmax_row"} : (memref<6304xf32>, memref<6304xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s85_403456, %ws_bmm_pack_b_201728_s11, %c201728) {kcert.stage = "s11_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm_0(%s89, %ws_bmm_pack_b_201728_s11, %s90, %c3152, %c64, %c2) {kcert.stage = "s11_archived_bmm_lanes_1"} : (memref<6304xf32>, memref<201728xf32>, memref<201728xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s90, %s91, %c201728) {kcert.stage = "s12_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_0(%s91, %s6, %s92, %s7, %c394, %c512, %c512) {kcert.stage = "s13_archived_gemm_tiles"} : (memref<201728xf32>, memref<262144xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s83, %s92, %s93, %c201728) {kcert.stage = "s14_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s93, %s12, %s13, %s94, %c394) {kcert.stage = "s15_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_1(%s94, %s8, %s98, %s9, %c394, %c2048, %c512) {kcert.stage = "s17_archived_gemm_tiles"} : (memref<201728xf32>, memref<1048576xf32>, memref<806912xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @l3_addmm_2(%s98, %s10, %s99, %s11, %c394, %c512, %c2048) {kcert.stage = "s19_archived_gemm_tiles"} : (memref<806912xf32>, memref<1048576xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s94, %s99, %s100, %c201728) {kcert.stage = "s20_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s100, %s14, %s15, %s101, %c394) {kcert.stage = "s21_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm(%s101, %s16, %s104, %s17, %c394, %c1536, %c512) {kcert.stage = "s23_archived_gemm_tiles"} : (memref<201728xf32>, memref<786432xf32>, memref<605184xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s104, %s105, %c605184) {kcert.stage = "s24_archived_elementwise"} : (memref<605184xf32>, memref<605184xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s105_0, %s106, %c201728) {kcert.stage = "s25_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s105_201728, %s107, %c201728) {kcert.stage = "s26_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s106, %ws_bmm_pack_a_201728_s27, %c201728) {kcert.stage = "s27_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_4(%s107, %ws_bmm_pack_b_201728_s27, %c201728) {kcert.stage = "s27_archived_bmm_lanes_1"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm(%ws_bmm_pack_a_201728_s27, %ws_bmm_pack_b_201728_s27, %s108, %c3152, %c2, %c64) {kcert.stage = "s27_archived_bmm_lanes_2"} : (memref<201728xf32>, memref<201728xf32>, memref<6304xf32>, index, index, index) -> ()
    func.call @softmax_row_0(%s108, %s109, %c3152) {kcert.stage = "s28_archived_softmax_row"} : (memref<6304xf32>, memref<6304xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s105_403456, %ws_bmm_pack_b_201728_s30, %c201728) {kcert.stage = "s30_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm_0(%s109, %ws_bmm_pack_b_201728_s30, %s110, %c3152, %c64, %c2) {kcert.stage = "s30_archived_bmm_lanes_1"} : (memref<6304xf32>, memref<201728xf32>, memref<201728xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s110, %s111, %c201728) {kcert.stage = "s31_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_0(%s111, %s18, %s112, %s19, %c394, %c512, %c512) {kcert.stage = "s32_archived_gemm_tiles"} : (memref<201728xf32>, memref<262144xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s101, %s112, %s113, %c201728) {kcert.stage = "s33_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s113, %s24, %s25, %s114, %c394) {kcert.stage = "s34_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_1(%s114, %s20, %s118, %s21, %c394, %c2048, %c512) {kcert.stage = "s36_archived_gemm_tiles"} : (memref<201728xf32>, memref<1048576xf32>, memref<806912xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @l3_addmm_2(%s118, %s22, %s119, %s23, %c394, %c512, %c2048) {kcert.stage = "s38_archived_gemm_tiles"} : (memref<806912xf32>, memref<1048576xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s114, %s119, %s120, %c201728) {kcert.stage = "s39_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s120, %s26, %s27, %s121, %c394) {kcert.stage = "s40_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm(%s121, %s28, %s124, %s29, %c394, %c1536, %c512) {kcert.stage = "s42_archived_gemm_tiles"} : (memref<201728xf32>, memref<786432xf32>, memref<605184xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s124, %s125, %c605184) {kcert.stage = "s43_archived_elementwise"} : (memref<605184xf32>, memref<605184xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s125_0, %s126, %c201728) {kcert.stage = "s44_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s125_201728, %s127, %c201728) {kcert.stage = "s45_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s126, %ws_bmm_pack_a_201728_s46, %c201728) {kcert.stage = "s46_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_4(%s127, %ws_bmm_pack_b_201728_s46, %c201728) {kcert.stage = "s46_archived_bmm_lanes_1"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm(%ws_bmm_pack_a_201728_s46, %ws_bmm_pack_b_201728_s46, %s128, %c3152, %c2, %c64) {kcert.stage = "s46_archived_bmm_lanes_2"} : (memref<201728xf32>, memref<201728xf32>, memref<6304xf32>, index, index, index) -> ()
    func.call @softmax_row_1(%s128, %s129, %c3152) {kcert.stage = "s47_archived_softmax_row"} : (memref<6304xf32>, memref<6304xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s125_403456, %ws_bmm_pack_b_201728_s49, %c201728) {kcert.stage = "s49_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm_0(%s129, %ws_bmm_pack_b_201728_s49, %s130, %c3152, %c64, %c2) {kcert.stage = "s49_archived_bmm_lanes_1"} : (memref<6304xf32>, memref<201728xf32>, memref<201728xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s130, %s131, %c201728) {kcert.stage = "s50_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_0(%s131, %s30, %s132, %s31, %c394, %c512, %c512) {kcert.stage = "s51_archived_gemm_tiles"} : (memref<201728xf32>, memref<262144xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s121, %s132, %s133, %c201728) {kcert.stage = "s52_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s133, %s36, %s37, %s134, %c394) {kcert.stage = "s53_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_1(%s134, %s32, %s138, %s33, %c394, %c2048, %c512) {kcert.stage = "s55_archived_gemm_tiles"} : (memref<201728xf32>, memref<1048576xf32>, memref<806912xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @l3_addmm_2(%s138, %s34, %s139, %s35, %c394, %c512, %c2048) {kcert.stage = "s57_archived_gemm_tiles"} : (memref<806912xf32>, memref<1048576xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s134, %s139, %s140, %c201728) {kcert.stage = "s58_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s140, %s38, %s39, %s141, %c394) {kcert.stage = "s59_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm(%s141, %s40, %s144, %s41, %c394, %c1536, %c512) {kcert.stage = "s61_archived_gemm_tiles"} : (memref<201728xf32>, memref<786432xf32>, memref<605184xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s144, %s145, %c605184) {kcert.stage = "s62_archived_elementwise"} : (memref<605184xf32>, memref<605184xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s145_0, %s146, %c201728) {kcert.stage = "s63_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s145_201728, %s147, %c201728) {kcert.stage = "s64_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s146, %ws_bmm_pack_a_201728_s65, %c201728) {kcert.stage = "s65_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_4(%s147, %ws_bmm_pack_b_201728_s65, %c201728) {kcert.stage = "s65_archived_bmm_lanes_1"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm(%ws_bmm_pack_a_201728_s65, %ws_bmm_pack_b_201728_s65, %s148, %c3152, %c2, %c64) {kcert.stage = "s65_archived_bmm_lanes_2"} : (memref<201728xf32>, memref<201728xf32>, memref<6304xf32>, index, index, index) -> ()
    func.call @softmax_row_2(%s148, %s149, %c3152) {kcert.stage = "s66_archived_softmax_row"} : (memref<6304xf32>, memref<6304xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s145_403456, %ws_bmm_pack_b_201728_s68, %c201728) {kcert.stage = "s68_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm_0(%s149, %ws_bmm_pack_b_201728_s68, %s150, %c3152, %c64, %c2) {kcert.stage = "s68_archived_bmm_lanes_1"} : (memref<6304xf32>, memref<201728xf32>, memref<201728xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s150, %s151, %c201728) {kcert.stage = "s69_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_0(%s151, %s42, %s152, %s43, %c394, %c512, %c512) {kcert.stage = "s70_archived_gemm_tiles"} : (memref<201728xf32>, memref<262144xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s141, %s152, %s153, %c201728) {kcert.stage = "s71_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s153, %s48, %s49, %s154, %c394) {kcert.stage = "s72_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_1(%s154, %s44, %s158, %s45, %c394, %c2048, %c512) {kcert.stage = "s74_archived_gemm_tiles"} : (memref<201728xf32>, memref<1048576xf32>, memref<806912xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @l3_addmm_2(%s158, %s46, %s159, %s47, %c394, %c512, %c2048) {kcert.stage = "s76_archived_gemm_tiles"} : (memref<806912xf32>, memref<1048576xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s154, %s159, %s160, %c201728) {kcert.stage = "s77_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s160, %s50, %s51, %s161, %c394) {kcert.stage = "s78_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm(%s161, %s52, %s164, %s53, %c394, %c1536, %c512) {kcert.stage = "s80_archived_gemm_tiles"} : (memref<201728xf32>, memref<786432xf32>, memref<605184xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s164, %s165, %c605184) {kcert.stage = "s81_archived_elementwise"} : (memref<605184xf32>, memref<605184xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s165_0, %s166, %c201728) {kcert.stage = "s82_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s165_201728, %s167, %c201728) {kcert.stage = "s83_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s166, %ws_bmm_pack_a_201728_s84, %c201728) {kcert.stage = "s84_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_4(%s167, %ws_bmm_pack_b_201728_s84, %c201728) {kcert.stage = "s84_archived_bmm_lanes_1"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm(%ws_bmm_pack_a_201728_s84, %ws_bmm_pack_b_201728_s84, %s168, %c3152, %c2, %c64) {kcert.stage = "s84_archived_bmm_lanes_2"} : (memref<201728xf32>, memref<201728xf32>, memref<6304xf32>, index, index, index) -> ()
    func.call @softmax_row_3(%s168, %s169, %c3152) {kcert.stage = "s85_archived_softmax_row"} : (memref<6304xf32>, memref<6304xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s165_403456, %ws_bmm_pack_b_201728_s87, %c201728) {kcert.stage = "s87_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm_0(%s169, %ws_bmm_pack_b_201728_s87, %s170, %c3152, %c64, %c2) {kcert.stage = "s87_archived_bmm_lanes_1"} : (memref<6304xf32>, memref<201728xf32>, memref<201728xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s170, %s171, %c201728) {kcert.stage = "s88_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_0(%s171, %s54, %s172, %s55, %c394, %c512, %c512) {kcert.stage = "s89_archived_gemm_tiles"} : (memref<201728xf32>, memref<262144xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s161, %s172, %s173, %c201728) {kcert.stage = "s90_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s173, %s60, %s61, %s174, %c394) {kcert.stage = "s91_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_1(%s174, %s56, %s178, %s57, %c394, %c2048, %c512) {kcert.stage = "s93_archived_gemm_tiles"} : (memref<201728xf32>, memref<1048576xf32>, memref<806912xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @l3_addmm_2(%s178, %s58, %s179, %s59, %c394, %c512, %c2048) {kcert.stage = "s95_archived_gemm_tiles"} : (memref<806912xf32>, memref<1048576xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s174, %s179, %s180, %c201728) {kcert.stage = "s96_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s180, %s62, %s63, %s181, %c394) {kcert.stage = "s97_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm(%s181, %s64, %s184, %s65, %c394, %c1536, %c512) {kcert.stage = "s99_archived_gemm_tiles"} : (memref<201728xf32>, memref<786432xf32>, memref<605184xf32>, memref<1536xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s184, %s185, %c605184) {kcert.stage = "s100_archived_elementwise"} : (memref<605184xf32>, memref<605184xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s185_0, %s186, %c201728) {kcert.stage = "s101_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_2(%sv_s185_201728, %s187, %c201728) {kcert.stage = "s102_archived_elementwise"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_3(%cast_s186, %ws_bmm_pack_a_201728_s103, %c201728) {kcert.stage = "s103_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_4(%s187, %ws_bmm_pack_b_201728_s103, %c201728) {kcert.stage = "s103_archived_bmm_lanes_1"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm(%ws_bmm_pack_a_201728_s103, %ws_bmm_pack_b_201728_s103, %s188, %c3152, %c2, %c64) {kcert.stage = "s103_archived_bmm_lanes_2"} : (memref<201728xf32>, memref<201728xf32>, memref<6304xf32>, index, index, index) -> ()
    func.call @softmax_row_4(%s188, %s189, %c3152) {kcert.stage = "s104_archived_softmax_row"} : (memref<6304xf32>, memref<6304xf32>, index) -> ()
    func.call @tensor_op_3(%sv_s185_403456, %ws_bmm_pack_b_201728_s106, %c201728) {kcert.stage = "s106_archived_bmm_lanes_0"} : (memref<201728xf32, strided<[1], offset: ?>>, memref<201728xf32>, index) -> ()
    func.call @l3_bmm_0(%s189, %ws_bmm_pack_b_201728_s106, %s190, %c3152, %c64, %c2) {kcert.stage = "s106_archived_bmm_lanes_1"} : (memref<6304xf32>, memref<201728xf32>, memref<201728xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s190, %s191, %c201728) {kcert.stage = "s107_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_0(%s191, %s66, %s192, %s67, %c394, %c512, %c512) {kcert.stage = "s108_archived_gemm_tiles"} : (memref<201728xf32>, memref<262144xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s181, %s192, %s193, %c201728) {kcert.stage = "s109_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s193, %s72, %s73, %s194, %c394) {kcert.stage = "s110_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @l3_addmm_1(%s194, %s68, %s198, %s69, %c394, %c2048, %c512) {kcert.stage = "s112_archived_gemm_tiles"} : (memref<201728xf32>, memref<1048576xf32>, memref<806912xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @l3_addmm_2(%s198, %s70, %s199, %s71, %c394, %c512, %c2048) {kcert.stage = "s114_archived_gemm_tiles"} : (memref<806912xf32>, memref<1048576xf32>, memref<201728xf32>, memref<512xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s194, %s199, %s200, %c201728) {kcert.stage = "s115_archived_elementwise"} : (memref<201728xf32>, memref<201728xf32>, memref<201728xf32>, index) -> ()
    func.call @layernorm_row(%s200, %s74, %s75, %s201, %c394) {kcert.stage = "s116_archived_layernorm_row"} : (memref<201728xf32>, memref<512xf32>, memref<512xf32>, memref<201728xf32>, index) -> ()
    func.call @tensor_op_7(%sv_s201_0, %ws_gemm_pack_a_1024_s118, %c1024) {kcert.stage = "s118_archived_gemm_padded_0"} : (memref<101376xf32, strided<[1], offset: ?>>, memref<1024xf32>, index) -> ()
    func.call @tensor_op_8(%ws_gemm_pack_a_1024_s118, %ws_gemm_pad_a_4096_s118, %c4096) {kcert.stage = "s118_archived_gemm_padded_1"} : (memref<1024xf32>, memref<4096xf32>, index) -> ()
    func.call @l3_addmm_3(%ws_gemm_pad_a_4096_s118, %s76, %ws_gemm_pad_c_16384_s118, %s77, %c8, %c2048, %c512) {kcert.stage = "s118_archived_gemm_padded_2"} : (memref<4096xf32>, memref<1048576xf32>, memref<16384xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @tensor_op_9(%ws_gemm_pad_c_16384_s118, %s204, %c4096) {kcert.stage = "s118_archived_gemm_padded_3"} : (memref<16384xf32>, memref<4096xf32>, index) -> ()
    func.call @tensor_op_10(%s204, %s205, %c4096) {kcert.stage = "s119_archived_elementwise"} : (memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @l3_addmm_4(%s205, %s78, %s206, %s79, %c2, %c10, %c2048) {kcert.stage = "s120_archived_gemm_folds"} : (memref<4096xf32>, memref<20480xf32>, memref<20xf32>, memref<10xf32>, index, index, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<301056xf32>, %buf1: memref<301056xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c16 = arith.constant 16 : index
    %c224 = arith.constant 224 : index
    %c256 = arith.constant 256 : index
    %c3584 = arith.constant 3584 : index
    %c50176 = arith.constant 50176 : index
    %c150528 = arith.constant 150528 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c16 : index
      %a0_t5 = arith.muli %a0_c5, %c1 : index
      %a0_q4 = arith.divui %i, %c16 : index
      %a0_c4 = arith.remui %a0_q4, %c16 : index
      %a0_t4 = arith.muli %a0_c4, %c224 : index
      %a0_q3 = arith.divui %i, %c256 : index
      %a0_c3 = arith.remui %a0_q3, %c14 : index
      %a0_t3 = arith.muli %a0_c3, %c16 : index
      %a0_q2 = arith.divui %i, %c3584 : index
      %a0_c2 = arith.remui %a0_q2, %c14 : index
      %a0_t2 = arith.muli %a0_c2, %c3584 : index
      %a0_q1 = arith.divui %i, %c50176 : index
      %a0_c1 = arith.remui %a0_q1, %c3 : index
      %a0_t1 = arith.muli %a0_c1, %c50176 : index
      %a0_q0 = arith.divui %i, %c150528 : index
      %a0_c0 = arith.remui %a0_q0, %c2 : index
      %a0_t0 = arith.muli %a0_c0, %c150528 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t4 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t3 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t2 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t1 : index
      %a0_s4 = arith.addi %a0_s3, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s4] : memref<301056xf32>
      memref.store %x0, %buf1[%i] : memref<301056xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<301056xf32>, %b: memref<393216xf32>, %c: memref<802816xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 768 : index
    %rb = arith.constant 392 : index
    %sb = arith.constant 192 : index
    %sa = arith.constant 192 : index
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
          %av = memref.load %a[%a_index] : memref<301056xf32>
          %bv = memref.load %b[%b_index] : memref<393216xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<802816xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<802816xf32>, %out: memref<200704xf32>, %bias: memref<512xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 512 : index
    %slice_pitch = arith.constant 200704 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<802816xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<512xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<200704xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat(%in_0: memref<512xf32>, %in_1: memref<200704xf32>, %output: memref<201728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c100864 = arith.constant 100864 : index
    %c512 = arith.constant 512 : index
    %c197 = arith.constant 197 : index
    %c1 = arith.constant 1 : index
    %c195 = arith.constant 195 : index
    %c196 = arith.constant 196 : index
    %c100352 = arith.constant 100352 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c100864 : index
      %cr = arith.divui %i, %c512 : index
      %c = arith.remui %cr, %c197 : index
      %r = arith.remui %i, %c512 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1 : index
      %cb0 = arith.muli %lc0, %c512 : index
      %ab0 = arith.addi %cb0, %zero : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<512xf32>
      %sh1 = arith.addi %c, %c195 : index
      %lc1 = arith.remui %sh1, %c196 : index
      %cb1 = arith.muli %lc1, %c512 : index
      %qb1 = arith.muli %q, %c100352 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<200704xf32>
      %lt0 = arith.cmpi ult, %c, %c1 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<201728xf32>, %buf1: memref<100864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c197 = arith.constant 197 : index
    %c512 = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201728xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c512 : index
      %a1_t2 = arith.muli %a1_c2, %c1 : index
      %a1_q1 = arith.divui %i, %c512 : index
      %a1_c1 = arith.remui %a1_q1, %c197 : index
      %a1_t1 = arith.muli %a1_c1, %c512 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<100864xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf0[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<201728xf32>, %b: memref<786432xf32>, %c: memref<605184xf32>, %bias: memref<1536xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<201728xf32>
          %bv = memref.load %b[%b_index] : memref<786432xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1536xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<605184xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<605184xf32>, %buf1: memref<605184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c197 = arith.constant 197 : index
    %c512 = arith.constant 512 : index
    %c1536 = arith.constant 1536 : index
    %c100864 = arith.constant 100864 : index
    %c201728 = arith.constant 201728 : index
    %c302592 = arith.constant 302592 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c512 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c512 : index
      %a0_c2 = arith.remui %a0_q2, %c197 : index
      %a0_t2 = arith.muli %a0_c2, %c1536 : index
      %a0_q1 = arith.divui %i, %c100864 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c302592 : index
      %a0_q0 = arith.divui %i, %c201728 : index
      %a0_c0 = arith.remui %a0_q0, %c3 : index
      %a0_t0 = arith.muli %a0_c0, %c512 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<605184xf32>
      memref.store %x0, %buf1[%i] : memref<605184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<201728xf32, strided<[1], offset: ?>>, %buf1: memref<201728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3EB504F3 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201728xf32, strided<[1], offset: ?>>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<201728xf32, strided<[1], offset: ?>>, %buf1: memref<201728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1576 = arith.constant 1576 : index
    %c100864 = arith.constant 100864 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c64 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c64 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c100864 : index
      %a0_q0 = arith.divui %i, %c128 : index
      %a0_c0 = arith.remui %a0_q0, %c1576 : index
      %a0_t0 = arith.muli %a0_c0, %c64 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<201728xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<201728xf32>, %buf1: memref<201728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1576 = arith.constant 1576 : index
    %c100864 = arith.constant 100864 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c100864 : index
      %a0_q1 = arith.divui %i, %c2 : index
      %a0_c1 = arith.remui %a0_q1, %c64 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c128 : index
      %a0_c0 = arith.remui %a0_q0, %c1576 : index
      %a0_t0 = arith.muli %a0_c0, %c64 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<201728xf32>
      memref.store %x0, %buf1[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<201728xf32>, %b: memref<201728xf32>, %c: memref<6304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 2 : index
    %rb = arith.constant 2 : index
    %sb = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<201728xf32>
          %bv = memref.load %b[%b_index] : memref<201728xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<6304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row(%x: memref<6304xf32>, %y: memref<6304xf32>, %rows: index) {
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
        %m0 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity) -> (f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<6304xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<6304xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          scf.yield %np0_1 : f32
        } {kcert.id = "loop0.0.0"}
        %s0 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero) -> (f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<6304xf32>
          %dq0_0 = arith.subf %vq0_0, %m0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<6304xf32>
          %dq0_1 = arith.subf %vq0_1, %m0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          scf.yield %nq0_1 : f32
        } {kcert.id = "loop0.0.1"}
        %inverse = arith.divf %unit, %s0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<6304xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %m0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %m0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<6304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @l3_bmm_0(%a: memref<6304xf32>, %b: memref<201728xf32>, %c: memref<201728xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2 : index
    %n = arith.constant 64 : index
    %rb = arith.constant 2 : index
    %sb = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<6304xf32>
          %bv = memref.load %b[%b_index] : memref<201728xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<201728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<201728xf32>, %buf1: memref<201728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c197 = arith.constant 197 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %c100864 = arith.constant 100864 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c64 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c128 : index
      %a0_q1 = arith.divui %i, %c512 : index
      %a0_c1 = arith.remui %a0_q1, %c197 : index
      %a0_t1 = arith.muli %a0_c1, %c1024 : index
      %a0_q0 = arith.divui %i, %c100864 : index
      %a0_c0 = arith.remui %a0_q0, %c2 : index
      %a0_t0 = arith.muli %a0_c0, %c64 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<201728xf32>
      memref.store %x0, %buf1[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm_0(%a: memref<201728xf32>, %b: memref<262144xf32>, %c: memref<201728xf32>, %bias: memref<512xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<201728xf32>
          %bv = memref.load %b[%b_index] : memref<262144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<512xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<201728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<201728xf32>, %buf1: memref<201728xf32>, %buf2: memref<201728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201728xf32>
      %x1 = memref.load %buf1[%i] : memref<201728xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<201728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @layernorm_row(%x: memref<201728xf32>, %gamma: memref<512xf32>, %beta: memref<512xf32>, %y: memref<201728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 512 : index
    %steps = arith.constant 16 : index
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
    %width_word = arith.constant 0x44000000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<201728xf32>
          %snext0 = arith.addf %scarry0, %svalue0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<201728xf32>
          %snext1 = arith.addf %scarry1, %svalue1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<201728xf32>
          %snext2 = arith.addf %scarry2, %svalue2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<201728xf32>
          %snext3 = arith.addf %scarry3, %svalue3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<201728xf32>
          %snext4 = arith.addf %scarry4, %svalue4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<201728xf32>
          %snext5 = arith.addf %scarry5, %svalue5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<201728xf32>
          %snext6 = arith.addf %scarry6, %svalue6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<201728xf32>
          %snext7 = arith.addf %scarry7, %svalue7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<201728xf32>
          %snext8 = arith.addf %scarry8, %svalue8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<201728xf32>
          %snext9 = arith.addf %scarry9, %svalue9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<201728xf32>
          %snext10 = arith.addf %scarry10, %svalue10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<201728xf32>
          %snext11 = arith.addf %scarry11, %svalue11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<201728xf32>
          %snext12 = arith.addf %scarry12, %svalue12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<201728xf32>
          %snext13 = arith.addf %scarry13, %svalue13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<201728xf32>
          %snext14 = arith.addf %scarry14, %svalue14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<201728xf32>
          %snext15 = arith.addf %scarry15, %svalue15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<201728xf32>
          %snext16 = arith.addf %scarry16, %svalue16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<201728xf32>
          %snext17 = arith.addf %scarry17, %svalue17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<201728xf32>
          %snext18 = arith.addf %scarry18, %svalue18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<201728xf32>
          %snext19 = arith.addf %scarry19, %svalue19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<201728xf32>
          %snext20 = arith.addf %scarry20, %svalue20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<201728xf32>
          %snext21 = arith.addf %scarry21, %svalue21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<201728xf32>
          %snext22 = arith.addf %scarry22, %svalue22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<201728xf32>
          %snext23 = arith.addf %scarry23, %svalue23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<201728xf32>
          %snext24 = arith.addf %scarry24, %svalue24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<201728xf32>
          %snext25 = arith.addf %scarry25, %svalue25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<201728xf32>
          %snext26 = arith.addf %scarry26, %svalue26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<201728xf32>
          %snext27 = arith.addf %scarry27, %svalue27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<201728xf32>
          %snext28 = arith.addf %scarry28, %svalue28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<201728xf32>
          %snext29 = arith.addf %scarry29, %svalue29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<201728xf32>
          %snext30 = arith.addf %scarry30, %svalue30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<201728xf32>
          %snext31 = arith.addf %scarry31, %svalue31 : f32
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
        %mean = arith.divf %sumtree4_0, %width_word : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<201728xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<201728xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<201728xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<201728xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<201728xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<201728xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<201728xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<201728xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<201728xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<201728xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<201728xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<201728xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<201728xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<201728xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<201728xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<201728xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<201728xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<201728xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<201728xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<201728xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<201728xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<201728xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<201728xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<201728xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<201728xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<201728xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<201728xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<201728xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<201728xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<201728xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<201728xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<201728xf32>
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
        %value = memref.load %x[%index] : memref<201728xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<512xf32>
        %bias = memref.load %beta[%column] : memref<512xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<201728xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @l3_addmm_1(%a: memref<201728xf32>, %b: memref<1048576xf32>, %c: memref<806912xf32>, %bias: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 2048 : index
    %pb = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<201728xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<2048xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<806912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_2(%a: memref<806912xf32>, %b: memref<1048576xf32>, %c: memref<201728xf32>, %bias: memref<512xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<806912xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<512xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<201728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_0(%x: memref<6304xf32>, %y: memref<6304xf32>, %rows: index) {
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
          %vp0_0 = memref.load %x[%ip0_0] : memref<6304xf32>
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
          %vq0_0 = memref.load %x[%iq0_0] : memref<6304xf32>
          %dq0_0 = arith.subf %vq0_0, %m0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          scf.yield %nq0_0 : f32
        } {kcert.id = "loop0.0.1"}
        %inverse = arith.divf %unit, %s0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<6304xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %m0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %m0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<6304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_row_1(%x: memref<6304xf32>, %y: memref<6304xf32>, %rows: index) {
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
          %v0_0 = memref.load %x[%i0_0] : memref<6304xf32>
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
        %xv = memref.load %x[%index] : memref<6304xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %m0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %m0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<6304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_row_2(%x: memref<6304xf32>, %y: memref<6304xf32>, %rows: index) {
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
          %vp0_0 = memref.load %x[%ip0_0] : memref<6304xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<6304xf32>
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
          %vq0_0 = memref.load %x[%iq0_0] : memref<6304xf32>
          %dq0_0 = arith.subf %vq0_0, %mt0_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<6304xf32>
          %dq1_0 = arith.subf %vq1_0, %mt0_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          scf.yield %nq0_0, %nq1_0 : f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s1 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<6304xf32>
        %difference = arith.subf %xv, %mt0_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.divf %numerator, %st0_0 : f32
        %lo = arith.cmpf ole, %mt0_0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %mt0_0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<6304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_row_3(%x: memref<6304xf32>, %y: memref<6304xf32>, %rows: index) {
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
          %vp0_0 = memref.load %x[%ip0_0] : memref<6304xf32>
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
          %vq0_0 = memref.load %x[%iq0_0] : memref<6304xf32>
          %dq0_0 = arith.subf %vq0_0, %m0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          scf.yield %nq0_0 : f32
        } {kcert.id = "loop0.0.1"}
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<6304xf32>
        %difference = arith.subf %xv, %m0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.divf %numerator, %s0 : f32
        %lo = arith.cmpf ole, %m0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %m0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<6304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_row_4(%x: memref<6304xf32>, %y: memref<6304xf32>, %rows: index) {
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
          %vp0_0 = memref.load %x[%ip0_0] : memref<6304xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<6304xf32>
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
          %vq0_0 = memref.load %x[%iq0_0] : memref<6304xf32>
          %dq0_0 = arith.subf %vq0_0, %mt0_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<6304xf32>
          %dq1_0 = arith.subf %vq1_0, %mt0_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          scf.yield %nq0_0, %nq1_0 : f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s1 : f32
        %inverse = arith.divf %unit, %st0_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<6304xf32>
        %difference = arith.subf %xv, %mt0_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        %lo = arith.cmpf ole, %mt0_0, %negative_infinity : f32
        %hi = arith.cmpf ole, %negative_infinity, %mt0_0 : f32
        %masked = arith.andi %lo, %hi : i1
        %safe = arith.select %masked, %positive_zero, %q : f32
        memref.store %safe, %y[%index] : memref<6304xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<101376xf32, strided<[1], offset: ?>>, %buf1: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c512 = arith.constant 512 : index
    %c100864 = arith.constant 100864 : index
    scf.for %i = %zero to %count step %one {
      %a0_q1 = arith.addi %i, %zero : index
      %a0_c1 = arith.remui %a0_q1, %c512 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c512 : index
      %a0_c0 = arith.remui %a0_q0, %c2 : index
      %a0_t0 = arith.muli %a0_c0, %c100864 : index
      %a0_s0 = arith.addi %a0_t1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s0] : memref<101376xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<1024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_8(%buf0: memref<1024xf32>, %buf1: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c1024 : index
      %x0 = memref.load %buf0[%w] : memref<1024xf32>
      memref.store %x0, %buf1[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm_3(%a: memref<4096xf32>, %b: memref<1048576xf32>, %c: memref<16384xf32>, %bias: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<4096xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<2048xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_9(%buf0: memref<16384xf32>, %buf1: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<16384xf32>
      memref.store %x0, %buf1[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_10(%buf0: memref<4096xf32>, %buf1: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fs = arith.constant 0x3F3504F3 : f32
    %fh = arith.constant 0x3F000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4096xf32>
      %g_z = arith.mulf %x0, %fs : f32
      %g_e = math.erf %g_z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %g_h = arith.mulf %x0, %fh : f32
      %g_w = arith.addf %f1, %g_e : f32
      %r = arith.mulf %g_h, %g_w : f32
      memref.store %r, %buf1[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm_4(%a: memref<4096xf32>, %b: memref<20480xf32>, %c: memref<20xf32>, %bias: memref<10xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 10 : index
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
          %av = memref.load %a[%a_index] : memref<4096xf32>
          %bv = memref.load %b[%b_index] : memref<20480xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<10xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<20xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
