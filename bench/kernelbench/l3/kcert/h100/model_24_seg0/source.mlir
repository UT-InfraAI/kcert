module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s114: memref<301056xf32>, %s0: memref<864xf32>, %s65: memref<1xi64>, %s68: memref<1xi64>, %s71: memref<1xi64>, %s74: memref<1xi64>, %s77: memref<1xi64>, %s80: memref<1xi64>, %s83: memref<1xi64>, %s86: memref<1xi64>, %s89: memref<1xi64>, %s92: memref<1xi64>, %s95: memref<1xi64>, %s98: memref<1xi64>, %s101: memref<1xi64>, %s104: memref<1xi64>, %s107: memref<1xi64>, %s110: memref<1xi64>, %s113: memref<1xi64>, %s63: memref<32xf32>, %s64: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<32xf32>, %s3: memref<3072xf32>, %s66: memref<96xf32>, %s67: memref<96xf32>, %s4: memref<96xf32>, %s5: memref<96xf32>, %s6: memref<864xf32>, %s69: memref<96xf32>, %s70: memref<96xf32>, %s7: memref<96xf32>, %s8: memref<96xf32>, %s9: memref<2304xf32>, %s10: memref<2304xf32>, %s11: memref<9216xf32>, %s72: memref<96xf32>, %s73: memref<96xf32>, %s12: memref<96xf32>, %s13: memref<96xf32>, %s14: memref<55296xf32>, %s75: memref<576xf32>, %s76: memref<576xf32>, %s15: memref<576xf32>, %s16: memref<576xf32>, %s17: memref<5184xf32>, %s78: memref<576xf32>, %s79: memref<576xf32>, %s18: memref<576xf32>, %s19: memref<576xf32>, %s20: memref<82944xf32>, %s21: memref<82944xf32>, %s22: memref<82944xf32>, %s81: memref<144xf32>, %s82: memref<144xf32>, %s23: memref<144xf32>, %s24: memref<144xf32>, %s25: memref<124416xf32>, %s84: memref<864xf32>, %s85: memref<864xf32>, %s26: memref<864xf32>, %s27: memref<864xf32>, %s28: memref<7776xf32>, %s87: memref<864xf32>, %s88: memref<864xf32>, %s29: memref<864xf32>, %s30: memref<864xf32>, %s31: memref<186624xf32>, %s32: memref<186624xf32>, %s33: memref<165888xf32>, %s90: memref<192xf32>, %s91: memref<192xf32>, %s34: memref<192xf32>, %s35: memref<192xf32>, %s36: memref<221184xf32>, %s93: memref<1152xf32>, %s94: memref<1152xf32>, %s37: memref<1152xf32>, %s38: memref<1152xf32>, %s39: memref<10368xf32>, %s96: memref<1152xf32>, %s97: memref<1152xf32>, %s40: memref<1152xf32>, %s41: memref<1152xf32>, %s42: memref<331776xf32>, %s43: memref<331776xf32>, %s44: memref<331776xf32>, %s99: memref<288xf32>, %s100: memref<288xf32>, %s45: memref<288xf32>, %s46: memref<288xf32>, %s47: memref<497664xf32>, %s102: memref<1728xf32>, %s103: memref<1728xf32>, %s48: memref<1728xf32>, %s49: memref<1728xf32>, %s50: memref<15552xf32>, %s105: memref<1728xf32>, %s106: memref<1728xf32>, %s51: memref<1728xf32>, %s52: memref<1728xf32>, %s53: memref<746496xf32>, %s54: memref<746496xf32>, %s55: memref<663552xf32>, %s108: memref<384xf32>, %s109: memref<384xf32>, %s56: memref<384xf32>, %s57: memref<384xf32>, %s58: memref<540672xf32>, %s111: memref<1408xf32>, %s112: memref<1408xf32>, %s59: memref<1408xf32>, %s60: memref<1408xf32>, %s61: memref<1408000xf32>, %s62: memref<1000xf32>, %s221: memref<2000xf32>) {
    %c677376 = arith.constant 677376 : index
    %c25088 = arith.constant 25088 : index
    %c32 = arith.constant 32 : index
    %c27 = arith.constant 27 : index
    %c802816 = arith.constant 802816 : index
    %c1 = arith.constant 1 : index
    %c6144 = arith.constant 6144 : index
    %c192 = arith.constant 192 : index
    %c12544 = arith.constant 12544 : index
    %c96 = arith.constant 96 : index
    %c2408448 = arith.constant 2408448 : index
    %c48 = arith.constant 48 : index
    %c1152 = arith.constant 1152 : index
    %c576 = arith.constant 576 : index
    %c2 = arith.constant 2 : index
    %c288 = arith.constant 288 : index
    %c144 = arith.constant 144 : index
    %c1728 = arith.constant 1728 : index
    %c864 = arith.constant 864 : index
    %c432 = arith.constant 432 : index
    %c384 = arith.constant 384 : index
    %c2304 = arith.constant 2304 : index
    %c3456 = arith.constant 3456 : index
    %c768 = arith.constant 768 : index
    %c2816 = arith.constant 2816 : index
    %c1408 = arith.constant 1408 : index
    %c11264 = arith.constant 11264 : index
    %c8 = arith.constant 8 : index
    %c1000 = arith.constant 1000 : index
    %c2000 = arith.constant 2000 : index
    %ws_conv_col_677376_s0 = memref.alloc() : memref<677376xf32>
    %ws_conv_part_802816_s0 = memref.alloc() : memref<802816xf32>
    %s115 = memref.alloc() : memref<802816xf32>
    %ws_bn_8192_a_s2 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s2 = memref.alloc() : memref<8192xf32>
    %s118 = memref.alloc() : memref<32xf32>
    %s119 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s2 = memref.alloc() : memref<32xf32>
    %s117 = memref.alloc() : memref<802816xf32>
    %ws_conv_wrep_6144_s5 = memref.alloc() : memref<6144xf32>
    %s120 = memref.alloc() : memref<2408448xf32>
    %ws_bn_24576_a_s6 = memref.alloc() : memref<24576xf32>
    %ws_bn_24576_b_s6 = memref.alloc() : memref<24576xf32>
    %s123 = memref.alloc() : memref<96xf32>
    %s124 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s6 = memref.alloc() : memref<96xf32>
    %s122 = memref.alloc() : memref<2408448xf32>
    %s125 = memref.alloc() : memref<2408448xf32>
    %ws_bn_24576_a_s10 = memref.alloc() : memref<24576xf32>
    %ws_bn_24576_b_s10 = memref.alloc() : memref<24576xf32>
    %s128 = memref.alloc() : memref<96xf32>
    %s129 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s10 = memref.alloc() : memref<96xf32>
    %s127 = memref.alloc() : memref<2408448xf32>
    %ws_reduce_12288_partial_s13 = memref.alloc() : memref<12288xf32>
    %s130 = memref.alloc() : memref<192xf32>
    %s131 = memref.alloc() : memref<48xf32>
    %s132 = memref.alloc() : memref<192xf32>
    %s133 = memref.alloc() : memref<192xf32>
    %s134 = memref.alloc() : memref<192xf32>
    %s137 = memref.alloc() : memref<96xf32>
    %s138 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s19 = memref.alloc() : memref<96xf32>
    %s136 = memref.alloc() : memref<192xf32>
    %s139 = memref.alloc() : memref<1152xf32>
    %s142 = memref.alloc() : memref<576xf32>
    %s143 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s22 = memref.alloc() : memref<576xf32>
    %s141 = memref.alloc() : memref<1152xf32>
    %s144 = memref.alloc() : memref<1152xf32>
    %s147 = memref.alloc() : memref<576xf32>
    %s148 = memref.alloc() : memref<576xf32>
    %ws_bn_576_var_s26 = memref.alloc() : memref<576xf32>
    %s146 = memref.alloc() : memref<1152xf32>
    %s149 = memref.alloc() : memref<1152xf32>
    %s150 = memref.alloc() : memref<288xf32>
    %s151 = memref.alloc() : memref<1152xf32>
    %s152 = memref.alloc() : memref<1152xf32>
    %s153 = memref.alloc() : memref<288xf32>
    %s156 = memref.alloc() : memref<144xf32>
    %s157 = memref.alloc() : memref<144xf32>
    %ws_bn_144_var_s35 = memref.alloc() : memref<144xf32>
    %s155 = memref.alloc() : memref<288xf32>
    %s158 = memref.alloc() : memref<1728xf32>
    %s161 = memref.alloc() : memref<864xf32>
    %s162 = memref.alloc() : memref<864xf32>
    %ws_bn_864_var_s38 = memref.alloc() : memref<864xf32>
    %s160 = memref.alloc() : memref<1728xf32>
    %s163 = memref.alloc() : memref<1728xf32>
    %s166 = memref.alloc() : memref<864xf32>
    %s167 = memref.alloc() : memref<864xf32>
    %ws_bn_864_var_s42 = memref.alloc() : memref<864xf32>
    %s165 = memref.alloc() : memref<1728xf32>
    %s168 = memref.alloc() : memref<1728xf32>
    %s169 = memref.alloc() : memref<432xf32>
    %s170 = memref.alloc() : memref<1728xf32>
    %s171 = memref.alloc() : memref<1728xf32>
    %s172 = memref.alloc() : memref<384xf32>
    %s175 = memref.alloc() : memref<192xf32>
    %s176 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s51 = memref.alloc() : memref<192xf32>
    %s174 = memref.alloc() : memref<384xf32>
    %s177 = memref.alloc() : memref<2304xf32>
    %s180 = memref.alloc() : memref<1152xf32>
    %s181 = memref.alloc() : memref<1152xf32>
    %ws_bn_1152_var_s54 = memref.alloc() : memref<1152xf32>
    %s179 = memref.alloc() : memref<2304xf32>
    %s182 = memref.alloc() : memref<2304xf32>
    %s185 = memref.alloc() : memref<1152xf32>
    %s186 = memref.alloc() : memref<1152xf32>
    %ws_bn_1152_var_s58 = memref.alloc() : memref<1152xf32>
    %s184 = memref.alloc() : memref<2304xf32>
    %s187 = memref.alloc() : memref<2304xf32>
    %s188 = memref.alloc() : memref<576xf32>
    %s189 = memref.alloc() : memref<2304xf32>
    %s190 = memref.alloc() : memref<2304xf32>
    %s191 = memref.alloc() : memref<576xf32>
    %s194 = memref.alloc() : memref<288xf32>
    %s195 = memref.alloc() : memref<288xf32>
    %ws_bn_288_var_s67 = memref.alloc() : memref<288xf32>
    %s193 = memref.alloc() : memref<576xf32>
    %s196 = memref.alloc() : memref<3456xf32>
    %s199 = memref.alloc() : memref<1728xf32>
    %s200 = memref.alloc() : memref<1728xf32>
    %ws_bn_1728_var_s70 = memref.alloc() : memref<1728xf32>
    %s198 = memref.alloc() : memref<3456xf32>
    %s201 = memref.alloc() : memref<3456xf32>
    %s204 = memref.alloc() : memref<1728xf32>
    %s205 = memref.alloc() : memref<1728xf32>
    %ws_bn_1728_var_s74 = memref.alloc() : memref<1728xf32>
    %s203 = memref.alloc() : memref<3456xf32>
    %s206 = memref.alloc() : memref<3456xf32>
    %s207 = memref.alloc() : memref<864xf32>
    %s208 = memref.alloc() : memref<3456xf32>
    %s209 = memref.alloc() : memref<3456xf32>
    %s210 = memref.alloc() : memref<768xf32>
    %s213 = memref.alloc() : memref<384xf32>
    %s214 = memref.alloc() : memref<384xf32>
    %ws_bn_384_var_s83 = memref.alloc() : memref<384xf32>
    %s212 = memref.alloc() : memref<768xf32>
    %s215 = memref.alloc() : memref<2816xf32>
    %s218 = memref.alloc() : memref<1408xf32>
    %s219 = memref.alloc() : memref<1408xf32>
    %ws_bn_1408_var_s86 = memref.alloc() : memref<1408xf32>
    %s217 = memref.alloc() : memref<2816xf32>
    %s220 = memref.alloc() : memref<2816xf32>
    %ws_gemm_pad_a_11264_s90 = memref.alloc() : memref<11264xf32>
    %ws_gemm_pad_c_8000_s90 = memref.alloc() : memref<8000xf32>
    func.call @conv_im2col(%s114, %ws_conv_col_677376_s0, %c677376) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<301056xf32>, memref<677376xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_677376_s0, %s0, %ws_conv_part_802816_s0, %c25088, %c32, %c27) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<677376xf32>, memref<864xf32>, memref<802816xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_802816_s0, %s115, %c802816) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<802816xf32>, memref<802816xf32>, index) -> ()
    func.call @tensor_op(%s65, %s68, %s71, %s74, %s77, %s80, %s83, %s86, %s89, %s92, %s95, %s98, %s101, %s104, %s107, %s110, %s113, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s115, %ws_bn_8192_a_s2, %ws_bn_8192_b_s2, %c32) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<802816xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s115, %ws_bn_8192_a_s2, %ws_bn_8192_b_s2, %s118, %s119, %ws_bn_32_var_s2, %s63, %s64, %c32) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<802816xf32>, memref<8192xf32>, memref<8192xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s115, %s118, %s119, %s1, %s2, %s117, %c802816) {kcert.stage = "s3_archived_bn_apply"} : (memref<802816xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<802816xf32>, index) -> ()
    func.call @conv_weight_replicate(%s3, %ws_conv_wrep_6144_s5, %c6144) {kcert.stage = "s5_archived_conv_grouped_gemm_0"} : (memref<3072xf32>, memref<6144xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_6144_s5, %s117, %s120, %c192, %c12544, %c32) {kcert.stage = "s5_archived_conv_grouped_gemm_1"} : (memref<6144xf32>, memref<802816xf32>, memref<2408448xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_0(%s120, %ws_bn_24576_a_s6, %ws_bn_24576_b_s6, %c96) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<2408448xf32>, memref<24576xf32>, memref<24576xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s120, %ws_bn_24576_a_s6, %ws_bn_24576_b_s6, %s123, %s124, %ws_bn_96_var_s6, %s66, %s67, %c96) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<2408448xf32>, memref<24576xf32>, memref<24576xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_0(%s120, %s123, %s124, %s4, %s5, %s122, %c2408448) {kcert.stage = "s7_archived_bn_apply"} : (memref<2408448xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<2408448xf32>, index) -> ()
    func.call @conv_folds(%s122, %s6, %s125, %c192) {kcert.stage = "s9_archived_conv_folds"} : (memref<2408448xf32>, memref<864xf32>, memref<2408448xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s125, %ws_bn_24576_a_s10, %ws_bn_24576_b_s10, %c96) {kcert.stage = "s10_archived_bn_stats_0"} : (memref<2408448xf32>, memref<24576xf32>, memref<24576xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s125, %ws_bn_24576_a_s10, %ws_bn_24576_b_s10, %s128, %s129, %ws_bn_96_var_s10, %s69, %s70, %c96) {kcert.stage = "s10_archived_bn_stats_1"} : (memref<2408448xf32>, memref<24576xf32>, memref<24576xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_0(%s125, %s128, %s129, %s7, %s8, %s127, %c2408448) {kcert.stage = "s11_archived_bn_apply"} : (memref<2408448xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<2408448xf32>, index) -> ()
    func.call @reduce(%s127, %ws_reduce_12288_partial_s13, %c192) {kcert.stage = "s13_archived_pool_0"} : (memref<2408448xf32>, memref<12288xf32>, index) -> ()
    func.call @reduce_0(%ws_reduce_12288_partial_s13, %s130, %c1) {kcert.stage = "s13_archived_pool_1"} : (memref<12288xf32>, memref<192xf32>, index) -> ()
    func.call @conv_folds_0(%s130, %s9, %s131, %c48) {kcert.stage = "s14_archived_conv_folds"} : (memref<192xf32>, memref<2304xf32>, memref<48xf32>, index) -> ()
    func.call @conv_folds_1(%s131, %s10, %s132, %c192) {kcert.stage = "s16_archived_conv_folds"} : (memref<48xf32>, memref<2304xf32>, memref<192xf32>, index) -> ()
    func.call @tensor_op_0(%s132, %s133, %c192) {kcert.stage = "s17_archived_elementwise"} : (memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @conv_folds_2(%s133, %s11, %s134, %c192) {kcert.stage = "s18_archived_conv_folds"} : (memref<192xf32>, memref<9216xf32>, memref<192xf32>, index) -> ()
    func.call @bn_stats(%s134, %s137, %s138, %ws_bn_96_var_s19, %s72, %s73, %c96) {kcert.stage = "s19_archived_bn_stats"} : (memref<192xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_1(%s134, %s137, %s138, %s12, %s13, %s136, %c192) {kcert.stage = "s20_archived_bn_apply"} : (memref<192xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<192xf32>, index) -> ()
    func.call @conv_folds_3(%s136, %s14, %s139, %c1152) {kcert.stage = "s21_archived_conv_folds"} : (memref<192xf32>, memref<55296xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_stats_0(%s139, %s142, %s143, %ws_bn_576_var_s22, %s75, %s76, %c576) {kcert.stage = "s22_archived_bn_stats"} : (memref<1152xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_2(%s139, %s142, %s143, %s15, %s16, %s141, %c1152) {kcert.stage = "s23_archived_bn_apply"} : (memref<1152xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1152xf32>, index) -> ()
    func.call @conv_folds_4(%s141, %s17, %s144, %c1152) {kcert.stage = "s25_archived_conv_folds"} : (memref<1152xf32>, memref<5184xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_stats_0(%s144, %s147, %s148, %ws_bn_576_var_s26, %s78, %s79, %c576) {kcert.stage = "s26_archived_bn_stats"} : (memref<1152xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, index) -> ()
    func.call @bn_apply_2(%s144, %s147, %s148, %s18, %s19, %s146, %c1152) {kcert.stage = "s27_archived_bn_apply"} : (memref<1152xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<576xf32>, memref<1152xf32>, index) -> ()
    func.call @pool(%s146, %s149, %c2) {kcert.stage = "s29_archived_pool"} : (memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @conv_folds_5(%s149, %s20, %s150, %c288) {kcert.stage = "s30_archived_conv_folds"} : (memref<1152xf32>, memref<82944xf32>, memref<288xf32>, index) -> ()
    func.call @conv_folds_6(%s150, %s21, %s151, %c1152) {kcert.stage = "s32_archived_conv_folds"} : (memref<288xf32>, memref<82944xf32>, memref<1152xf32>, index) -> ()
    func.call @tensor_op_1(%s151, %s152, %c1152) {kcert.stage = "s33_archived_elementwise"} : (memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @conv_folds_7(%s152, %s22, %s153, %c288) {kcert.stage = "s34_archived_conv_folds"} : (memref<1152xf32>, memref<82944xf32>, memref<288xf32>, index) -> ()
    func.call @bn_stats_1(%s153, %s156, %s157, %ws_bn_144_var_s35, %s81, %s82, %c144) {kcert.stage = "s35_archived_bn_stats"} : (memref<288xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, index) -> ()
    func.call @bn_apply_3(%s153, %s156, %s157, %s23, %s24, %s155, %c288) {kcert.stage = "s36_archived_bn_apply"} : (memref<288xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<144xf32>, memref<288xf32>, index) -> ()
    func.call @conv_folds_8(%s155, %s25, %s158, %c1728) {kcert.stage = "s37_archived_conv_folds"} : (memref<288xf32>, memref<124416xf32>, memref<1728xf32>, index) -> ()
    func.call @bn_stats_2(%s158, %s161, %s162, %ws_bn_864_var_s38, %s84, %s85, %c864) {kcert.stage = "s38_archived_bn_stats"} : (memref<1728xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, index) -> ()
    func.call @bn_apply_4(%s158, %s161, %s162, %s26, %s27, %s160, %c1728) {kcert.stage = "s39_archived_bn_apply"} : (memref<1728xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<1728xf32>, index) -> ()
    func.call @conv_folds_9(%s160, %s28, %s163, %c1728) {kcert.stage = "s41_archived_conv_folds"} : (memref<1728xf32>, memref<7776xf32>, memref<1728xf32>, index) -> ()
    func.call @bn_stats_2(%s163, %s166, %s167, %ws_bn_864_var_s42, %s87, %s88, %c864) {kcert.stage = "s42_archived_bn_stats"} : (memref<1728xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, index) -> ()
    func.call @bn_apply_4(%s163, %s166, %s167, %s29, %s30, %s165, %c1728) {kcert.stage = "s43_archived_bn_apply"} : (memref<1728xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<864xf32>, memref<1728xf32>, index) -> ()
    func.call @pool_0(%s165, %s168, %c2) {kcert.stage = "s45_archived_pool"} : (memref<1728xf32>, memref<1728xf32>, index) -> ()
    func.call @conv_folds_10(%s168, %s31, %s169, %c432) {kcert.stage = "s46_archived_conv_folds"} : (memref<1728xf32>, memref<186624xf32>, memref<432xf32>, index) -> ()
    func.call @conv_folds_11(%s169, %s32, %s170, %c1728) {kcert.stage = "s48_archived_conv_folds"} : (memref<432xf32>, memref<186624xf32>, memref<1728xf32>, index) -> ()
    func.call @tensor_op_2(%s170, %s171, %c1728) {kcert.stage = "s49_archived_elementwise"} : (memref<1728xf32>, memref<1728xf32>, index) -> ()
    func.call @conv_folds_12(%s171, %s33, %s172, %c384) {kcert.stage = "s50_archived_conv_folds"} : (memref<1728xf32>, memref<165888xf32>, memref<384xf32>, index) -> ()
    func.call @bn_stats_3(%s172, %s175, %s176, %ws_bn_192_var_s51, %c192) {kcert.stage = "s51_archived_bn_stats_0"} : (memref<384xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_update(%s90, %s91, %s175, %ws_bn_192_var_s51, %c192) {kcert.stage = "s51_archived_bn_stats_1"} : (memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_5(%s172, %s175, %s176, %s34, %s35, %s174, %c384) {kcert.stage = "s52_archived_bn_apply"} : (memref<384xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<384xf32>, index) -> ()
    func.call @conv_folds_13(%s174, %s36, %s177, %c2304) {kcert.stage = "s53_archived_conv_folds"} : (memref<384xf32>, memref<221184xf32>, memref<2304xf32>, index) -> ()
    func.call @bn_stats_4(%s177, %s180, %s181, %ws_bn_1152_var_s54, %s93, %s94, %c1152) {kcert.stage = "s54_archived_bn_stats"} : (memref<2304xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_apply_6(%s177, %s180, %s181, %s37, %s38, %s179, %c2304) {kcert.stage = "s55_archived_bn_apply"} : (memref<2304xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<2304xf32>, index) -> ()
    func.call @conv_folds_14(%s179, %s39, %s182, %c2304) {kcert.stage = "s57_archived_conv_folds"} : (memref<2304xf32>, memref<10368xf32>, memref<2304xf32>, index) -> ()
    func.call @bn_stats_4(%s182, %s185, %s186, %ws_bn_1152_var_s58, %s96, %s97, %c1152) {kcert.stage = "s58_archived_bn_stats"} : (memref<2304xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, index) -> ()
    func.call @bn_apply_6(%s182, %s185, %s186, %s40, %s41, %s184, %c2304) {kcert.stage = "s59_archived_bn_apply"} : (memref<2304xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<1152xf32>, memref<2304xf32>, index) -> ()
    func.call @pool_1(%s184, %s187, %c2) {kcert.stage = "s61_archived_pool"} : (memref<2304xf32>, memref<2304xf32>, index) -> ()
    func.call @conv_folds_15(%s187, %s42, %s188, %c576) {kcert.stage = "s62_archived_conv_folds"} : (memref<2304xf32>, memref<331776xf32>, memref<576xf32>, index) -> ()
    func.call @conv_folds_16(%s188, %s43, %s189, %c2304) {kcert.stage = "s64_archived_conv_folds"} : (memref<576xf32>, memref<331776xf32>, memref<2304xf32>, index) -> ()
    func.call @tensor_op_3(%s189, %s190, %c2304) {kcert.stage = "s65_archived_elementwise"} : (memref<2304xf32>, memref<2304xf32>, index) -> ()
    func.call @conv_folds_17(%s190, %s44, %s191, %c576) {kcert.stage = "s66_archived_conv_folds"} : (memref<2304xf32>, memref<331776xf32>, memref<576xf32>, index) -> ()
    func.call @bn_stats_5(%s191, %s194, %s195, %ws_bn_288_var_s67, %s99, %s100, %c288) {kcert.stage = "s67_archived_bn_stats"} : (memref<576xf32>, memref<288xf32>, memref<288xf32>, memref<288xf32>, memref<288xf32>, memref<288xf32>, index) -> ()
    func.call @bn_apply_7(%s191, %s194, %s195, %s45, %s46, %s193, %c576) {kcert.stage = "s68_archived_bn_apply"} : (memref<576xf32>, memref<288xf32>, memref<288xf32>, memref<288xf32>, memref<288xf32>, memref<576xf32>, index) -> ()
    func.call @conv_folds_18(%s193, %s47, %s196, %c3456) {kcert.stage = "s69_archived_conv_folds"} : (memref<576xf32>, memref<497664xf32>, memref<3456xf32>, index) -> ()
    func.call @bn_stats_6(%s196, %s199, %s200, %ws_bn_1728_var_s70, %s102, %s103, %c1728) {kcert.stage = "s70_archived_bn_stats"} : (memref<3456xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, index) -> ()
    func.call @bn_apply_8(%s196, %s199, %s200, %s48, %s49, %s198, %c3456) {kcert.stage = "s71_archived_bn_apply"} : (memref<3456xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<3456xf32>, index) -> ()
    func.call @conv_folds_19(%s198, %s50, %s201, %c3456) {kcert.stage = "s73_archived_conv_folds"} : (memref<3456xf32>, memref<15552xf32>, memref<3456xf32>, index) -> ()
    func.call @bn_stats_6(%s201, %s204, %s205, %ws_bn_1728_var_s74, %s105, %s106, %c1728) {kcert.stage = "s74_archived_bn_stats"} : (memref<3456xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, index) -> ()
    func.call @bn_apply_8(%s201, %s204, %s205, %s51, %s52, %s203, %c3456) {kcert.stage = "s75_archived_bn_apply"} : (memref<3456xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<1728xf32>, memref<3456xf32>, index) -> ()
    func.call @pool_2(%s203, %s206, %c2) {kcert.stage = "s77_archived_pool"} : (memref<3456xf32>, memref<3456xf32>, index) -> ()
    func.call @conv_folds_20(%s206, %s53, %s207, %c864) {kcert.stage = "s78_archived_conv_folds"} : (memref<3456xf32>, memref<746496xf32>, memref<864xf32>, index) -> ()
    func.call @conv_folds_21(%s207, %s54, %s208, %c3456) {kcert.stage = "s80_archived_conv_folds"} : (memref<864xf32>, memref<746496xf32>, memref<3456xf32>, index) -> ()
    func.call @tensor_op_4(%s208, %s209, %c3456) {kcert.stage = "s81_archived_elementwise"} : (memref<3456xf32>, memref<3456xf32>, index) -> ()
    func.call @conv_folds_22(%s209, %s55, %s210, %c768) {kcert.stage = "s82_archived_conv_folds"} : (memref<3456xf32>, memref<663552xf32>, memref<768xf32>, index) -> ()
    func.call @bn_stats_7(%s210, %s213, %s214, %ws_bn_384_var_s83, %s108, %s109, %c384) {kcert.stage = "s83_archived_bn_stats"} : (memref<768xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, index) -> ()
    func.call @bn_apply_9(%s210, %s213, %s214, %s56, %s57, %s212, %c768) {kcert.stage = "s84_archived_bn_apply"} : (memref<768xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<384xf32>, memref<768xf32>, index) -> ()
    func.call @conv_folds_23(%s212, %s58, %s215, %c2816) {kcert.stage = "s85_archived_conv_folds"} : (memref<768xf32>, memref<540672xf32>, memref<2816xf32>, index) -> ()
    func.call @bn_stats_8(%s215, %s218, %s219, %ws_bn_1408_var_s86, %s111, %s112, %c1408) {kcert.stage = "s86_archived_bn_stats"} : (memref<2816xf32>, memref<1408xf32>, memref<1408xf32>, memref<1408xf32>, memref<1408xf32>, memref<1408xf32>, index) -> ()
    func.call @bn_apply_10(%s215, %s218, %s219, %s59, %s60, %s217, %c2816) {kcert.stage = "s87_archived_bn_apply"} : (memref<2816xf32>, memref<1408xf32>, memref<1408xf32>, memref<1408xf32>, memref<1408xf32>, memref<2816xf32>, index) -> ()
    func.call @pool_3(%s217, %s220, %c2) {kcert.stage = "s89_archived_pool"} : (memref<2816xf32>, memref<2816xf32>, index) -> ()
    func.call @tensor_op_5(%s220, %ws_gemm_pad_a_11264_s90, %c11264) {kcert.stage = "s90_archived_gemm_padded_0"} : (memref<2816xf32>, memref<11264xf32>, index) -> ()
    func.call @l3_addmm(%ws_gemm_pad_a_11264_s90, %s61, %ws_gemm_pad_c_8000_s90, %s62, %c8, %c1000, %c1408) {kcert.stage = "s90_archived_gemm_padded_1"} : (memref<11264xf32>, memref<1408000xf32>, memref<8000xf32>, memref<1000xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%ws_gemm_pad_c_8000_s90, %s221, %c2000) {kcert.stage = "s90_archived_gemm_padded_2"} : (memref<8000xf32>, memref<2000xf32>, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<301056xf32>, %output: memref<677376xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c27 = arith.constant 27 : index
    %c112 = arith.constant 112 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c225 = arith.constant 225 : index
    %c223 = arith.constant 223 : index
    %c224 = arith.constant 224 : index
    %c150528 = arith.constant 150528 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c27 : index
      %bp = arith.divui %i, %c27 : index
      %b = arith.divui %bp, %c12544 : index
      %p = arith.remui %bp, %c12544 : index
      %oh = arith.divui %p, %c112 : index
      %ow = arith.remui %p, %c112 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c225 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c223 : index
      %ic_h = arith.remui %sh_h, %c224 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c225 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c223 : index
      %ic_w = arith.remui %sh_w, %c224 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c150528 : index
      %chan = arith.muli %icl, %c50176 : index
      %rowo = arith.muli %ic_h, %c224 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<301056xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<677376xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<677376xf32>, %b: memref<864xf32>, %c: memref<802816xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 27 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 27 : index
    %rb = arith.constant 25088 : index
    %sb = arith.constant 27 : index
    %sa = arith.constant 27 : index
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
          %av = memref.load %a[%a_index] : memref<677376xf32>
          %bv = memref.load %b[%b_index] : memref<864xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<802816xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<802816xf32>, %out: memref<802816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c12544 : index
      %r = arith.divui %i, %c12544 : index
      %channel = arith.remui %r, %c32 : index
      %b = arith.divui %r, %c32 : index
      %bp0 = arith.muli %b, %c12544 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c32 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<802816xf32>
      memref.store %v, %out[%i] : memref<802816xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %count: index) {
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
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<802816xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 401408 : index
    %chunk = arith.constant 98 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<802816xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<802816xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<8192xf32>
        memref.store %t2, %partial2[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<802816xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %running_mean: memref<32xf32>, %running_var: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46C40000 : f32
    %fdegrees = arith.constant 0x46C3FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<802816xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<8192xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<8192xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<32xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<32xf32>
        memref.store %var, %variance[%slot_index] : memref<32xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<32xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<32xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<32xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<32xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply(%x: memref<802816xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<802816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 32 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<802816xf32>
      %mean = memref.load %save_mean[%channel] : memref<32xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<32xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<32xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<32xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<802816xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate(%input: memref<3072xf32>, %output: memref<6144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3072 = arith.constant 3072 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c3072 : index
      %v = memref.load %input[%src] : memref<3072xf32>
      memref.store %v, %output[%i] : memref<6144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<6144xf32>, %b: memref<802816xf32>, %c: memref<2408448xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 12544 : index
    %rb = arith.constant 96 : index
    %sb = arith.constant 401408 : index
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
          %av = memref.load %a[%a_index] : memref<6144xf32>
          %bv = memref.load %b[%b_index] : memref<802816xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2408448xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<2408448xf32>, %partial: memref<24576xf32>, %partial2: memref<24576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 1204224 : index
    %chunk = arith.constant 98 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<2408448xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<2408448xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<24576xf32>
        memref.store %t2, %partial2[%out_index] : memref<24576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<2408448xf32>, %partial: memref<24576xf32>, %partial2: memref<24576xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46C40000 : f32
    %fdegrees = arith.constant 0x46C3FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<2408448xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<24576xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<24576xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<96xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<96xf32>
        memref.store %var, %variance[%slot_index] : memref<96xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<96xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<96xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<96xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<96xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_0(%x: memref<2408448xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<2408448xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 96 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2408448xf32>
      %mean = memref.load %save_mean[%channel] : memref<96xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<96xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<96xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<96xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<2408448xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds(%input: memref<2408448xf32>, %weight: memref<864xf32>, %output: memref<2408448xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %c1204224 = arith.constant 1204224 : index
    %c12544 = arith.constant 12544 : index
    %c9 = arith.constant 9 : index
    %c112 = arith.constant 112 : index
    %c3 = arith.constant 3 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c96 : index
      %channel = arith.remui %r, %c96 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c1204224 : index
      %gbase = arith.muli %group, %c12544 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c12544 : index
      scf.for %p = %zero to %c12544 step %one {
        %oh = arith.divui %p, %c112 : index
        %ow = arith.remui %p, %c112 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c113 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c111 : index
          %ic_h = arith.remui %sh_h, %c112 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c113 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c111 : index
          %ic_w = arith.remui %sh_w, %c112 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c12544 : index
          %rowo = arith.muli %ic_h, %c112 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<2408448xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<864xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2408448xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce(%input: memref<2408448xf32>, %output: memref<12288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 64 : index
    %lanes = arith.constant 196 : index
    %sk = arith.constant 64 : index
    %k12544 = arith.constant 12544 : index
    %k1 = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_t0 = arith.muli %outer, %k12544 : index
      %o_addr = arith.addi %o_t0, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k1 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<2408448xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %total, %output[%out_index] : memref<12288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_0(%input: memref<12288xf32>, %output: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 192 : index
    %lanes = arith.constant 64 : index
    %sk = arith.constant 1 : index
    %k64 = arith.constant 64 : index
    %k0 = arith.constant 0 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x46440000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k64 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<12288xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %quotient = arith.divf %total, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %quotient, %output[%out_index] : memref<192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_0(%input: memref<192xf32>, %weight: memref<2304xf32>, %output: memref<48xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c24 = arith.constant 24 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c24 : index
      %channel = arith.remui %r, %c24 : index
      %group = arith.divui %channel, %c24 : index
      %bbase = arith.muli %batch, %c96 : index
      %gbase = arith.muli %group, %c96 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c96 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c96 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<192xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<2304xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %ep0 = arith.cmpf ole, %sum, %f00000000 : f32
        %er0 = arith.select %ep0, %f00000000, %sum : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %er0, %output[%oidx] : memref<48xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_1(%input: memref<48xf32>, %weight: memref<2304xf32>, %output: memref<192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c24 = arith.constant 24 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c96 : index
      %channel = arith.remui %r, %c96 : index
      %group = arith.divui %channel, %c96 : index
      %bbase = arith.muli %batch, %c24 : index
      %gbase = arith.muli %group, %c24 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c24 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c24 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<48xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<2304xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<192xf32>, %buf1: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<192xf32>
      %s_n = arith.cmpf ogt, %f0, %x0 : f32
      %s_m = arith.mulf %x0, %fm1 : f32
      %s_t = arith.select %s_n, %x0, %s_m : f32
      %s_e = math.exp %s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %s_d = arith.addf %f1, %s_e : f32
      %s_u = arith.select %s_n, %s_e, %f1 : f32
      %r = arith.divf %s_u, %s_d : f32
      memref.store %r, %buf1[%i] : memref<192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_2(%input: memref<192xf32>, %weight: memref<9216xf32>, %output: memref<192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c96 : index
      %channel = arith.remui %r, %c96 : index
      %group = arith.divui %channel, %c96 : index
      %bbase = arith.muli %batch, %c96 : index
      %gbase = arith.muli %group, %c96 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c96 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c96 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<192xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<9216xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<192xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %running_mean: memref<96xf32>, %running_var: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 96 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<192xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<192xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<96xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<96xf32>
        memref.store %var, %variance[%slot_index] : memref<96xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<96xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<96xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<96xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<96xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_1(%x: memref<192xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 96 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<192xf32>
      %mean = memref.load %save_mean[%channel] : memref<96xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<96xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<96xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<96xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_3(%input: memref<192xf32>, %weight: memref<55296xf32>, %output: memref<1152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c576 = arith.constant 576 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c576 : index
      %channel = arith.remui %r, %c576 : index
      %group = arith.divui %channel, %c576 : index
      %bbase = arith.muli %batch, %c96 : index
      %gbase = arith.muli %group, %c96 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c96 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c96 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<192xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<55296xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_0(%x: memref<1152xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %variance: memref<576xf32>, %running_mean: memref<576xf32>, %running_var: memref<576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 576 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<1152xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<1152xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<576xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<576xf32>
        memref.store %var, %variance[%slot_index] : memref<576xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<576xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<576xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<576xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<576xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_2(%x: memref<1152xf32>, %save_mean: memref<576xf32>, %save_invstd: memref<576xf32>, %weight: memref<576xf32>, %bias: memref<576xf32>, %y: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 576 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1152xf32>
      %mean = memref.load %save_mean[%channel] : memref<576xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<576xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<576xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<576xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<1152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_4(%input: memref<1152xf32>, %weight: memref<5184xf32>, %output: memref<1152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c576 = arith.constant 576 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c576 : index
      %channel = arith.remui %r, %c576 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c576 : index
      %gbase = arith.muli %group, %c1 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c2 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c0 : index
          %ic_h = arith.remui %sh_h, %c1 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c2 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c0 : index
          %ic_w = arith.remui %sh_w, %c1 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %ic_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<1152xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<5184xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%input: memref<1152xf32>, %output: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 1 : index
    %width = arith.constant 1 : index
    %plane = arith.constant 1 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 576 : index
    %outer_pitch = arith.constant 576 : index
    %lane_major = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x3F800000 : f32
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
          %loaded = memref.load %input[%address] : memref<1152xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<1152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_5(%input: memref<1152xf32>, %weight: memref<82944xf32>, %output: memref<288xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %c576 = arith.constant 576 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c144 : index
      %channel = arith.remui %r, %c144 : index
      %group = arith.divui %channel, %c144 : index
      %bbase = arith.muli %batch, %c576 : index
      %gbase = arith.muli %group, %c576 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c576 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c576 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<1152xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<82944xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %ep0 = arith.cmpf ole, %sum, %f00000000 : f32
        %er0 = arith.select %ep0, %f00000000, %sum : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %er0, %output[%oidx] : memref<288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_6(%input: memref<288xf32>, %weight: memref<82944xf32>, %output: memref<1152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c576 = arith.constant 576 : index
    %c144 = arith.constant 144 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c576 : index
      %channel = arith.remui %r, %c576 : index
      %group = arith.divui %channel, %c576 : index
      %bbase = arith.muli %batch, %c144 : index
      %gbase = arith.muli %group, %c144 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c144 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c144 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<288xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<82944xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<1152xf32>, %buf1: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1152xf32>
      %s_n = arith.cmpf ogt, %f0, %x0 : f32
      %s_m = arith.mulf %x0, %fm1 : f32
      %s_t = arith.select %s_n, %x0, %s_m : f32
      %s_e = math.exp %s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %s_d = arith.addf %f1, %s_e : f32
      %s_u = arith.select %s_n, %s_e, %f1 : f32
      %r = arith.divf %s_u, %s_d : f32
      memref.store %r, %buf1[%i] : memref<1152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_7(%input: memref<1152xf32>, %weight: memref<82944xf32>, %output: memref<288xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c144 = arith.constant 144 : index
    %c576 = arith.constant 576 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c144 : index
      %channel = arith.remui %r, %c144 : index
      %group = arith.divui %channel, %c144 : index
      %bbase = arith.muli %batch, %c576 : index
      %gbase = arith.muli %group, %c576 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c576 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c576 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<1152xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<82944xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_1(%x: memref<288xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %variance: memref<144xf32>, %running_mean: memref<144xf32>, %running_var: memref<144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 144 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<288xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<288xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<144xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<144xf32>
        memref.store %var, %variance[%slot_index] : memref<144xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<144xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<144xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<144xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<144xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_3(%x: memref<288xf32>, %save_mean: memref<144xf32>, %save_invstd: memref<144xf32>, %weight: memref<144xf32>, %bias: memref<144xf32>, %y: memref<288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 144 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<288xf32>
      %mean = memref.load %save_mean[%channel] : memref<144xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<144xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<144xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<144xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_8(%input: memref<288xf32>, %weight: memref<124416xf32>, %output: memref<1728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c864 = arith.constant 864 : index
    %c144 = arith.constant 144 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c864 : index
      %channel = arith.remui %r, %c864 : index
      %group = arith.divui %channel, %c864 : index
      %bbase = arith.muli %batch, %c144 : index
      %gbase = arith.muli %group, %c144 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c144 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c144 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<288xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<124416xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_2(%x: memref<1728xf32>, %save_mean: memref<864xf32>, %save_invstd: memref<864xf32>, %variance: memref<864xf32>, %running_mean: memref<864xf32>, %running_var: memref<864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 864 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<1728xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<1728xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<864xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<864xf32>
        memref.store %var, %variance[%slot_index] : memref<864xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<864xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<864xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<864xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<864xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_4(%x: memref<1728xf32>, %save_mean: memref<864xf32>, %save_invstd: memref<864xf32>, %weight: memref<864xf32>, %bias: memref<864xf32>, %y: memref<1728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 864 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1728xf32>
      %mean = memref.load %save_mean[%channel] : memref<864xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<864xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<864xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<864xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<1728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_9(%input: memref<1728xf32>, %weight: memref<7776xf32>, %output: memref<1728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c864 = arith.constant 864 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c864 : index
      %channel = arith.remui %r, %c864 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c864 : index
      %gbase = arith.muli %group, %c1 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c2 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c0 : index
          %ic_h = arith.remui %sh_h, %c1 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c2 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c0 : index
          %ic_w = arith.remui %sh_w, %c1 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %ic_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<1728xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<7776xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_0(%input: memref<1728xf32>, %output: memref<1728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 1 : index
    %width = arith.constant 1 : index
    %plane = arith.constant 1 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 864 : index
    %outer_pitch = arith.constant 864 : index
    %lane_major = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x3F800000 : f32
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
          %loaded = memref.load %input[%address] : memref<1728xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<1728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_10(%input: memref<1728xf32>, %weight: memref<186624xf32>, %output: memref<432xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c216 = arith.constant 216 : index
    %c864 = arith.constant 864 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c216 : index
      %channel = arith.remui %r, %c216 : index
      %group = arith.divui %channel, %c216 : index
      %bbase = arith.muli %batch, %c864 : index
      %gbase = arith.muli %group, %c864 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c864 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c864 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<1728xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<186624xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %ep0 = arith.cmpf ole, %sum, %f00000000 : f32
        %er0 = arith.select %ep0, %f00000000, %sum : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %er0, %output[%oidx] : memref<432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_11(%input: memref<432xf32>, %weight: memref<186624xf32>, %output: memref<1728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c864 = arith.constant 864 : index
    %c216 = arith.constant 216 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c864 : index
      %channel = arith.remui %r, %c864 : index
      %group = arith.divui %channel, %c864 : index
      %bbase = arith.muli %batch, %c216 : index
      %gbase = arith.muli %group, %c216 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c216 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c216 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<432xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<186624xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<1728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<1728xf32>, %buf1: memref<1728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1728xf32>
      %s_n = arith.cmpf ogt, %f0, %x0 : f32
      %s_m = arith.mulf %x0, %fm1 : f32
      %s_t = arith.select %s_n, %x0, %s_m : f32
      %s_e = math.exp %s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %s_d = arith.addf %f1, %s_e : f32
      %s_u = arith.select %s_n, %s_e, %f1 : f32
      %r = arith.divf %s_u, %s_d : f32
      memref.store %r, %buf1[%i] : memref<1728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_12(%input: memref<1728xf32>, %weight: memref<165888xf32>, %output: memref<384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c864 = arith.constant 864 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c192 : index
      %channel = arith.remui %r, %c192 : index
      %group = arith.divui %channel, %c192 : index
      %bbase = arith.muli %batch, %c864 : index
      %gbase = arith.muli %group, %c864 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c864 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c864 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<1728xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<165888xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_3(%x: memref<384xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 192 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<384xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<384xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<192xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<192xf32>
        memref.store %var, %variance[%slot_index] : memref<192xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_update(%running_mean: memref<192xf32>, %running_var: memref<192xf32>, %save_mean: memref<192xf32>, %variance: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<192xf32>
      %mean = memref.load %save_mean[%i] : memref<192xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<192xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<192xf32>
      %old_var = memref.load %running_var[%i] : memref<192xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_5(%x: memref<384xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<384xf32>
      %mean = memref.load %save_mean[%channel] : memref<192xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<192xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<192xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<192xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_13(%input: memref<384xf32>, %weight: memref<221184xf32>, %output: memref<2304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1152 = arith.constant 1152 : index
    %c192 = arith.constant 192 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1152 : index
      %channel = arith.remui %r, %c1152 : index
      %group = arith.divui %channel, %c1152 : index
      %bbase = arith.muli %batch, %c192 : index
      %gbase = arith.muli %group, %c192 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c192 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c192 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<384xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<221184xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_4(%x: memref<2304xf32>, %save_mean: memref<1152xf32>, %save_invstd: memref<1152xf32>, %variance: memref<1152xf32>, %running_mean: memref<1152xf32>, %running_var: memref<1152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 1152 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<2304xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<2304xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<1152xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<1152xf32>
        memref.store %var, %variance[%slot_index] : memref<1152xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<1152xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<1152xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<1152xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<1152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_6(%x: memref<2304xf32>, %save_mean: memref<1152xf32>, %save_invstd: memref<1152xf32>, %weight: memref<1152xf32>, %bias: memref<1152xf32>, %y: memref<2304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 1152 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2304xf32>
      %mean = memref.load %save_mean[%channel] : memref<1152xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1152xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1152xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1152xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<2304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_14(%input: memref<2304xf32>, %weight: memref<10368xf32>, %output: memref<2304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1152 = arith.constant 1152 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1152 : index
      %channel = arith.remui %r, %c1152 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c1152 : index
      %gbase = arith.muli %group, %c1 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c2 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c0 : index
          %ic_h = arith.remui %sh_h, %c1 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c2 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c0 : index
          %ic_w = arith.remui %sh_w, %c1 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %ic_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<2304xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<10368xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_1(%input: memref<2304xf32>, %output: memref<2304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 1 : index
    %width = arith.constant 1 : index
    %plane = arith.constant 1 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1152 : index
    %outer_pitch = arith.constant 1152 : index
    %lane_major = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x3F800000 : f32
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
          %loaded = memref.load %input[%address] : memref<2304xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<2304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_15(%input: memref<2304xf32>, %weight: memref<331776xf32>, %output: memref<576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c288 = arith.constant 288 : index
    %c1152 = arith.constant 1152 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c288 : index
      %channel = arith.remui %r, %c288 : index
      %group = arith.divui %channel, %c288 : index
      %bbase = arith.muli %batch, %c1152 : index
      %gbase = arith.muli %group, %c1152 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c1152 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c1152 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<2304xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<331776xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %ep0 = arith.cmpf ole, %sum, %f00000000 : f32
        %er0 = arith.select %ep0, %f00000000, %sum : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %er0, %output[%oidx] : memref<576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_16(%input: memref<576xf32>, %weight: memref<331776xf32>, %output: memref<2304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1152 = arith.constant 1152 : index
    %c288 = arith.constant 288 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1152 : index
      %channel = arith.remui %r, %c1152 : index
      %group = arith.divui %channel, %c1152 : index
      %bbase = arith.muli %batch, %c288 : index
      %gbase = arith.muli %group, %c288 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c288 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c288 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<576xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<331776xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<2304xf32>, %buf1: memref<2304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2304xf32>
      %s_n = arith.cmpf ogt, %f0, %x0 : f32
      %s_m = arith.mulf %x0, %fm1 : f32
      %s_t = arith.select %s_n, %x0, %s_m : f32
      %s_e = math.exp %s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %s_d = arith.addf %f1, %s_e : f32
      %s_u = arith.select %s_n, %s_e, %f1 : f32
      %r = arith.divf %s_u, %s_d : f32
      memref.store %r, %buf1[%i] : memref<2304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_17(%input: memref<2304xf32>, %weight: memref<331776xf32>, %output: memref<576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c288 = arith.constant 288 : index
    %c1152 = arith.constant 1152 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c288 : index
      %channel = arith.remui %r, %c288 : index
      %group = arith.divui %channel, %c288 : index
      %bbase = arith.muli %batch, %c1152 : index
      %gbase = arith.muli %group, %c1152 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c1152 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c1152 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<2304xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<331776xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_5(%x: memref<576xf32>, %save_mean: memref<288xf32>, %save_invstd: memref<288xf32>, %variance: memref<288xf32>, %running_mean: memref<288xf32>, %running_var: memref<288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 288 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<576xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<576xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<288xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<288xf32>
        memref.store %var, %variance[%slot_index] : memref<288xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<288xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<288xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<288xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<288xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_7(%x: memref<576xf32>, %save_mean: memref<288xf32>, %save_invstd: memref<288xf32>, %weight: memref<288xf32>, %bias: memref<288xf32>, %y: memref<576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 288 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<576xf32>
      %mean = memref.load %save_mean[%channel] : memref<288xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<288xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<288xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<288xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_18(%input: memref<576xf32>, %weight: memref<497664xf32>, %output: memref<3456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1728 = arith.constant 1728 : index
    %c288 = arith.constant 288 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1728 : index
      %channel = arith.remui %r, %c1728 : index
      %group = arith.divui %channel, %c1728 : index
      %bbase = arith.muli %batch, %c288 : index
      %gbase = arith.muli %group, %c288 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c288 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c288 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<576xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<497664xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<3456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_6(%x: memref<3456xf32>, %save_mean: memref<1728xf32>, %save_invstd: memref<1728xf32>, %variance: memref<1728xf32>, %running_mean: memref<1728xf32>, %running_var: memref<1728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 1728 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<3456xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<3456xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<1728xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<1728xf32>
        memref.store %var, %variance[%slot_index] : memref<1728xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<1728xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<1728xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<1728xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<1728xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_8(%x: memref<3456xf32>, %save_mean: memref<1728xf32>, %save_invstd: memref<1728xf32>, %weight: memref<1728xf32>, %bias: memref<1728xf32>, %y: memref<3456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 1728 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<3456xf32>
      %mean = memref.load %save_mean[%channel] : memref<1728xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1728xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1728xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1728xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<3456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_19(%input: memref<3456xf32>, %weight: memref<15552xf32>, %output: memref<3456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1728 = arith.constant 1728 : index
    %c1 = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1728 : index
      %channel = arith.remui %r, %c1728 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c1728 : index
      %gbase = arith.muli %group, %c1 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c9 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c9 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c9 : index
          %tap = arith.remui %t, %c9 : index
          %kh = arith.divui %tap, %c3 : index
          %kw = arith.remui %tap, %c3 : index
          %pc_h = arith.addi %oh, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c1 : index
          %hi_h = arith.cmpi ult, %pc_h, %c2 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c0 : index
          %ic_h = arith.remui %sh_h, %c1 : index
          %pc_w = arith.addi %ow, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c1 : index
          %hi_w = arith.cmpi ult, %pc_w, %c2 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c0 : index
          %ic_w = arith.remui %sh_w, %c1 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %ic_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<3456xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<15552xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<3456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_2(%input: memref<3456xf32>, %output: memref<3456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 1 : index
    %width = arith.constant 1 : index
    %plane = arith.constant 1 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1728 : index
    %outer_pitch = arith.constant 1728 : index
    %lane_major = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x3F800000 : f32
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
          %loaded = memref.load %input[%address] : memref<3456xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<3456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_20(%input: memref<3456xf32>, %weight: memref<746496xf32>, %output: memref<864xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c432 = arith.constant 432 : index
    %c1728 = arith.constant 1728 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c432 : index
      %channel = arith.remui %r, %c432 : index
      %group = arith.divui %channel, %c432 : index
      %bbase = arith.muli %batch, %c1728 : index
      %gbase = arith.muli %group, %c1728 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c1728 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c1728 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<3456xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<746496xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %ep0 = arith.cmpf ole, %sum, %f00000000 : f32
        %er0 = arith.select %ep0, %f00000000, %sum : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %er0, %output[%oidx] : memref<864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_folds_21(%input: memref<864xf32>, %weight: memref<746496xf32>, %output: memref<3456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1728 = arith.constant 1728 : index
    %c432 = arith.constant 432 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1728 : index
      %channel = arith.remui %r, %c1728 : index
      %group = arith.divui %channel, %c1728 : index
      %bbase = arith.muli %batch, %c432 : index
      %gbase = arith.muli %group, %c432 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c432 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c432 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<864xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<746496xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<3456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<3456xf32>, %buf1: memref<3456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<3456xf32>
      %s_n = arith.cmpf ogt, %f0, %x0 : f32
      %s_m = arith.mulf %x0, %fm1 : f32
      %s_t = arith.select %s_n, %x0, %s_m : f32
      %s_e = math.exp %s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %s_d = arith.addf %f1, %s_e : f32
      %s_u = arith.select %s_n, %s_e, %f1 : f32
      %r = arith.divf %s_u, %s_d : f32
      memref.store %r, %buf1[%i] : memref<3456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_22(%input: memref<3456xf32>, %weight: memref<663552xf32>, %output: memref<768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c1728 = arith.constant 1728 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c384 : index
      %channel = arith.remui %r, %c384 : index
      %group = arith.divui %channel, %c384 : index
      %bbase = arith.muli %batch, %c1728 : index
      %gbase = arith.muli %group, %c1728 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c1728 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c1728 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<3456xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<663552xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_7(%x: memref<768xf32>, %save_mean: memref<384xf32>, %save_invstd: memref<384xf32>, %variance: memref<384xf32>, %running_mean: memref<384xf32>, %running_var: memref<384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 384 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<768xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<768xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<384xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<384xf32>
        memref.store %var, %variance[%slot_index] : memref<384xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<384xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<384xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<384xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<384xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_9(%x: memref<768xf32>, %save_mean: memref<384xf32>, %save_invstd: memref<384xf32>, %weight: memref<384xf32>, %bias: memref<384xf32>, %y: memref<768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 384 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<768xf32>
      %mean = memref.load %save_mean[%channel] : memref<384xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<384xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<384xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<384xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds_23(%input: memref<768xf32>, %weight: memref<540672xf32>, %output: memref<2816xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1408 = arith.constant 1408 : index
    %c384 = arith.constant 384 : index
    %c1 = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c1408 : index
      %channel = arith.remui %r, %c1408 : index
      %group = arith.divui %channel, %c1408 : index
      %bbase = arith.muli %batch, %c384 : index
      %gbase = arith.muli %group, %c384 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c384 : index
      %obase = arith.muli %r, %c1 : index
      scf.for %p = %zero to %c1 step %one {
        %oh = arith.divui %p, %c1 : index
        %ow = arith.remui %p, %c1 : index
        %sum = scf.for %t = %zero to %c384 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c1 : index
          %tap = arith.remui %t, %c1 : index
          %kh = arith.divui %tap, %c1 : index
          %kw = arith.remui %tap, %c1 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1 : index
          %rowo = arith.muli %pc_h, %c1 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<768xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<540672xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<2816xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_8(%x: memref<2816xf32>, %save_mean: memref<1408xf32>, %save_invstd: memref<1408xf32>, %variance: memref<1408xf32>, %running_mean: memref<1408xf32>, %running_var: memref<1408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 1408 : index
    %d = arith.constant 2 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x40000000 : f32
    %fdegrees = arith.constant 0x3F800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<2816xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
          %q_v = memref.load %x[%q_a] : memref<2816xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<1408xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<1408xf32>
        memref.store %var, %variance[%slot_index] : memref<1408xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<1408xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<1408xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<1408xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<1408xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_10(%x: memref<2816xf32>, %save_mean: memref<1408xf32>, %save_invstd: memref<1408xf32>, %weight: memref<1408xf32>, %bias: memref<1408xf32>, %y: memref<2816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 1408 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<2816xf32>
      %mean = memref.load %save_mean[%channel] : memref<1408xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<1408xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<1408xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<1408xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<2816xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_3(%input: memref<2816xf32>, %output: memref<2816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 1 : index
    %width = arith.constant 1 : index
    %plane = arith.constant 1 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1408 : index
    %outer_pitch = arith.constant 1408 : index
    %lane_major = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x3F800000 : f32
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
          %loaded = memref.load %input[%address] : memref<2816xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<2816xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<2816xf32>, %buf1: memref<11264xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2816 = arith.constant 2816 : index
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c2816 : index
      %x0 = memref.load %buf0[%w] : memref<2816xf32>
      memref.store %x0, %buf1[%i] : memref<11264xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<11264xf32>, %b: memref<1408000xf32>, %c: memref<8000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1408 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 1408 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<11264xf32>
          %bv = memref.load %b[%b_index] : memref<1408000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1000xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<8000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<8000xf32>, %buf1: memref<2000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<8000xf32>
      memref.store %x0, %buf1[%i] : memref<2000xf32>
    } {kcert.id = "elem"}
    return
  }
}
