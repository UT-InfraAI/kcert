module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s52: memref<50331648xf32>, %s0: memref<14112xf32>, %s1: memref<96xf32>, %s2: memref<1536xf32>, %s56: memref<16257024xf32>, %s3: memref<16xf32>, %s4: memref<1024xf32>, %s5: memref<64xf32>, %s6: memref<9216xf32>, %s7: memref<64xf32>, %s8: memref<2048xf32>, %s60: memref<16257024xf32>, %s9: memref<16xf32>, %s10: memref<1024xf32>, %s11: memref<64xf32>, %s12: memref<9216xf32>, %s13: memref<64xf32>, %s63: memref<130056192xf32>, %s14: memref<4096xf32>, %s64: memref<32514048xf32>, %s15: memref<32xf32>, %s16: memref<4096xf32>, %s17: memref<128xf32>, %s18: memref<36864xf32>, %s19: memref<128xf32>, %s68: memref<65028096xf32>, %s20: memref<8192xf32>, %s70: memref<8128512xf32>, %s21: memref<32xf32>, %s22: memref<4096xf32>, %s23: memref<128xf32>, %s24: memref<36864xf32>, %s25: memref<128xf32>, %s73: memref<65028096xf32>, %s26: memref<12288xf32>, %s74: memref<12192768xf32>, %s27: memref<48xf32>, %s28: memref<9216xf32>, %s29: memref<192xf32>, %s30: memref<82944xf32>, %s31: memref<192xf32>, %s77: memref<97542144xf32>, %s32: memref<18432xf32>, %s78: memref<12192768xf32>, %s33: memref<48xf32>, %s34: memref<9216xf32>, %s35: memref<192xf32>, %s36: memref<82944xf32>, %s37: memref<192xf32>, %s81: memref<97542144xf32>, %s38: memref<24576xf32>, %s82: memref<16257024xf32>, %s39: memref<64xf32>, %s40: memref<16384xf32>, %s41: memref<256xf32>, %s42: memref<147456xf32>, %s43: memref<256xf32>, %s86: memref<31490048xf32>, %s44: memref<32768xf32>, %s88: memref<3936256xf32>, %s45: memref<64xf32>, %ws_nhwc_s88_v1: memref<3936256xf32>, %s46: memref<16384xf32>, %s47: memref<256xf32>, %s48: memref<147456xf32>, %s49: memref<256xf32>, %ws_conv_col_31522816_s61: memref<31522816xf32>, %s50: memref<512000xf32>, %s51: memref<1000xf32>, %s93: memref<64000xf32>) {
    %c6144 = arith.constant 6144 : index
    %c393271296 = arith.constant 393271296 : index
    %c98304 = arith.constant 98304 : index
    %c1024 = arith.constant 1024 : index
    %c15876 = arith.constant 15876 : index
    %c96 = arith.constant 96 : index
    %c16257024 = arith.constant 16257024 : index
    %c4096 = arith.constant 4096 : index
    %c65028096 = arith.constant 65028096 : index
    %c130056192 = arith.constant 130056192 : index
    %c131072 = arith.constant 131072 : index
    %c128 = arith.constant 128 : index
    %c2048 = arith.constant 2048 : index
    %c32514048 = arith.constant 32514048 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %c260112384 = arith.constant 260112384 : index
    %c16384 = arith.constant 16384 : index
    %c8128512 = arith.constant 8128512 : index
    %c262144 = arith.constant 262144 : index
    %c3969 = arith.constant 3969 : index
    %c3072 = arith.constant 3072 : index
    %c12192768 = arith.constant 12192768 : index
    %c589824 = arith.constant 589824 : index
    %c12288 = arith.constant 12288 : index
    %c48 = arith.constant 48 : index
    %c48771072 = arith.constant 48771072 : index
    %c97542144 = arith.constant 97542144 : index
    %c1048576 = arith.constant 1048576 : index
    %c64 = arith.constant 64 : index
    %c32768 = arith.constant 32768 : index
    %c3936256 = arith.constant 3936256 : index
    %c61504 = arith.constant 61504 : index
    %c256 = arith.constant 256 : index
    %c15745024 = arith.constant 15745024 : index
    %c31490048 = arith.constant 31490048 : index
    %c31522816 = arith.constant 31522816 : index
    %c61568 = arith.constant 61568 : index
    %c1000 = arith.constant 1000 : index
    %c512 = arith.constant 512 : index
    %c61504000 = arith.constant 61504000 : index
    %s53 = memref.alloc() : memref<393271296xf32>
    %s54 = memref.alloc() : memref<97542144xf32>
    %ws_conv_wrep_98304_s3 = memref.alloc() : memref<98304xf32>
    %s57 = memref.alloc() : memref<65028096xf32>
    %s58 = memref.alloc() : memref<65028096xf32>
    %s59 = memref.alloc() : memref<130056192xf32>
    %ws_conv_wrep_131072_s10 = memref.alloc() : memref<131072xf32>
    %s61 = memref.alloc() : memref<65028096xf32>
    %s62 = memref.alloc() : memref<65028096xf32>
    %s65 = memref.alloc() : memref<130056192xf32>
    %s66 = memref.alloc() : memref<130056192xf32>
    %s67 = memref.alloc() : memref<260112384xf32>
    %ws_conv_wrep_262144_s27 = memref.alloc() : memref<262144xf32>
    %s71 = memref.alloc() : memref<32514048xf32>
    %s72 = memref.alloc() : memref<32514048xf32>
    %ws_conv_wrep_589824_s34 = memref.alloc() : memref<589824xf32>
    %s75 = memref.alloc() : memref<48771072xf32>
    %s76 = memref.alloc() : memref<48771072xf32>
    %ws_conv_wrep_589824_s41 = memref.alloc() : memref<589824xf32>
    %s79 = memref.alloc() : memref<48771072xf32>
    %s80 = memref.alloc() : memref<48771072xf32>
    %ws_conv_wrep_1048576_s48 = memref.alloc() : memref<1048576xf32>
    %s83 = memref.alloc() : memref<65028096xf32>
    %s84 = memref.alloc() : memref<65028096xf32>
    %s85 = memref.alloc() : memref<130056192xf32>
    %s89 = memref.alloc() : memref<15745024xf32>
    %s90 = memref.alloc() : memref<15745024xf32>
    %ws_nchw_s89_v2 = memref.alloc() : memref<15745024xf32>
    %s91 = memref.alloc() : memref<31490048xf32>
    %ws_conv_part_61568000_s61 = memref.alloc() : memref<61568000xf32>
    %s92 = memref.alloc() : memref<61504000xf32>
    func.call @conv2d(%s52, %s0, %s53, %c6144) {kcert.stage = "s0_nchw_conv_0"} : (memref<50331648xf32>, memref<14112xf32>, memref<393271296xf32>, index) -> ()
    func.call @conv_epilogue(%s53, %s1, %c393271296) {kcert.stage = "s0_nchw_conv_1"} : (memref<393271296xf32>, memref<96xf32>, index) -> ()
    func.call @pool(%s53, %s54, %c6144) {kcert.stage = "s2_archived_pool"} : (memref<393271296xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_weight_replicate(%s2, %ws_conv_wrep_98304_s3, %c98304) {kcert.stage = "s3_archived_conv_grouped_gemm_0"} : (memref<1536xf32>, memref<98304xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_98304_s3, %s54, %s56, %c1024, %c15876, %c96) {kcert.stage = "s3_archived_conv_grouped_gemm_1"} : (memref<98304xf32>, memref<97542144xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_epilogue_0(%s56, %s3, %c16257024) {kcert.stage = "s3_archived_conv_grouped_gemm_2"} : (memref<16257024xf32>, memref<16xf32>, index) -> ()
    func.call @conv2d_0(%s56, %s4, %s57, %c4096) {kcert.stage = "s5_archived_conv_direct_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_1(%s57, %s5, %c65028096) {kcert.stage = "s5_archived_conv_direct_1"} : (memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @conv2d_1(%s56, %s6, %s58, %c4096) {kcert.stage = "s7_archived_conv_tf32_0"} : (memref<16257024xf32>, memref<9216xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_1(%s58, %s7, %c65028096) {kcert.stage = "s7_archived_conv_tf32_1"} : (memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @cat(%s57, %s58, %s59, %c130056192) {kcert.stage = "s9_archived_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s8, %ws_conv_wrep_131072_s10, %c131072) {kcert.stage = "s10_archived_conv_grouped_gemm_0"} : (memref<2048xf32>, memref<131072xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_131072_s10, %s59, %s60, %c1024, %c15876, %c128) {kcert.stage = "s10_archived_conv_grouped_gemm_1"} : (memref<131072xf32>, memref<130056192xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_epilogue_0(%s60, %s9, %c16257024) {kcert.stage = "s10_archived_conv_grouped_gemm_2"} : (memref<16257024xf32>, memref<16xf32>, index) -> ()
    func.call @conv2d_0(%s60, %s10, %s61, %c4096) {kcert.stage = "s12_archived_conv_direct_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_1(%s61, %s11, %c65028096) {kcert.stage = "s12_archived_conv_direct_1"} : (memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @conv2d_1(%s60, %s12, %s62, %c4096) {kcert.stage = "s14_archived_conv_tf32_0"} : (memref<16257024xf32>, memref<9216xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_1(%s62, %s13, %c65028096) {kcert.stage = "s14_archived_conv_tf32_1"} : (memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @cat(%s61, %s62, %s63, %c130056192) {kcert.stage = "s16_archived_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv2d_2(%s63, %s14, %s64, %c2048) {kcert.stage = "s17_archived_conv_tf32_0"} : (memref<130056192xf32>, memref<4096xf32>, memref<32514048xf32>, index) -> ()
    func.call @conv_epilogue_2(%s64, %s15, %c32514048) {kcert.stage = "s17_archived_conv_tf32_1"} : (memref<32514048xf32>, memref<32xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s16, %s64, %s65, %c8192, %c15876, %c32) {kcert.stage = "s19_archived_conv_1x1_tf32_0"} : (memref<4096xf32>, memref<32514048xf32>, memref<130056192xf32>, index, index, index) -> ()
    func.call @conv_epilogue_3(%s65, %s17, %c130056192) {kcert.stage = "s19_archived_conv_1x1_tf32_1"} : (memref<130056192xf32>, memref<128xf32>, index) -> ()
    func.call @conv2d_3(%s64, %s18, %s66, %c8192) {kcert.stage = "s21_archived_conv_tf32_0"} : (memref<32514048xf32>, memref<36864xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_epilogue_3(%s66, %s19, %c130056192) {kcert.stage = "s21_archived_conv_tf32_1"} : (memref<130056192xf32>, memref<128xf32>, index) -> ()
    func.call @cat_0(%s65, %s66, %s67, %c260112384) {kcert.stage = "s23_archived_cat"} : (memref<130056192xf32>, memref<130056192xf32>, memref<260112384xf32>, index) -> ()
    func.call @pool_0(%s67, %s68, %c16384) {kcert.stage = "s24_archived_pool"} : (memref<260112384xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv2d_4(%s68, %s20, %s70, %c2048) {kcert.stage = "s25_archived_conv_tf32_0"} : (memref<65028096xf32>, memref<8192xf32>, memref<8128512xf32>, index) -> ()
    func.call @conv_epilogue_4(%s70, %s21, %c8128512) {kcert.stage = "s25_archived_conv_tf32_1"} : (memref<8128512xf32>, memref<32xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s22, %ws_conv_wrep_262144_s27, %c262144) {kcert.stage = "s27_archived_conv_grouped_gemm_0"} : (memref<4096xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_262144_s27, %s70, %s71, %c8192, %c3969, %c32) {kcert.stage = "s27_archived_conv_grouped_gemm_1"} : (memref<262144xf32>, memref<8128512xf32>, memref<32514048xf32>, index, index, index) -> ()
    func.call @conv_epilogue_5(%s71, %s23, %c32514048) {kcert.stage = "s27_archived_conv_grouped_gemm_2"} : (memref<32514048xf32>, memref<128xf32>, index) -> ()
    func.call @conv2d_5(%s70, %s24, %s72, %c8192) {kcert.stage = "s29_archived_conv_tf32_0"} : (memref<8128512xf32>, memref<36864xf32>, memref<32514048xf32>, index) -> ()
    func.call @conv_epilogue_5(%s72, %s25, %c32514048) {kcert.stage = "s29_archived_conv_tf32_1"} : (memref<32514048xf32>, memref<128xf32>, index) -> ()
    func.call @cat_1(%s71, %s72, %s73, %c65028096) {kcert.stage = "s31_archived_cat"} : (memref<32514048xf32>, memref<32514048xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv2d_6(%s73, %s26, %s74, %c3072) {kcert.stage = "s32_archived_conv_tf32_0"} : (memref<65028096xf32>, memref<12288xf32>, memref<12192768xf32>, index) -> ()
    func.call @conv_epilogue_6(%s74, %s27, %c12192768) {kcert.stage = "s32_archived_conv_tf32_1"} : (memref<12192768xf32>, memref<48xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s28, %ws_conv_wrep_589824_s34, %c589824) {kcert.stage = "s34_archived_conv_grouped_gemm_0"} : (memref<9216xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_589824_s34, %s74, %s75, %c12288, %c3969, %c48) {kcert.stage = "s34_archived_conv_grouped_gemm_1"} : (memref<589824xf32>, memref<12192768xf32>, memref<48771072xf32>, index, index, index) -> ()
    func.call @conv_epilogue_7(%s75, %s29, %c48771072) {kcert.stage = "s34_archived_conv_grouped_gemm_2"} : (memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @conv2d_7(%s74, %s30, %s76, %c12288) {kcert.stage = "s36_archived_conv_tf32_0"} : (memref<12192768xf32>, memref<82944xf32>, memref<48771072xf32>, index) -> ()
    func.call @conv_epilogue_7(%s76, %s31, %c48771072) {kcert.stage = "s36_archived_conv_tf32_1"} : (memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @cat_2(%s75, %s76, %s77, %c97542144) {kcert.stage = "s38_archived_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv2d_8(%s77, %s32, %s78, %c3072) {kcert.stage = "s39_archived_conv_tf32_0"} : (memref<97542144xf32>, memref<18432xf32>, memref<12192768xf32>, index) -> ()
    func.call @conv_epilogue_6(%s78, %s33, %c12192768) {kcert.stage = "s39_archived_conv_tf32_1"} : (memref<12192768xf32>, memref<48xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s34, %ws_conv_wrep_589824_s41, %c589824) {kcert.stage = "s41_archived_conv_grouped_gemm_0"} : (memref<9216xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_589824_s41, %s78, %s79, %c12288, %c3969, %c48) {kcert.stage = "s41_archived_conv_grouped_gemm_1"} : (memref<589824xf32>, memref<12192768xf32>, memref<48771072xf32>, index, index, index) -> ()
    func.call @conv_epilogue_7(%s79, %s35, %c48771072) {kcert.stage = "s41_archived_conv_grouped_gemm_2"} : (memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @conv2d_7(%s78, %s36, %s80, %c12288) {kcert.stage = "s43_archived_conv_tf32_0"} : (memref<12192768xf32>, memref<82944xf32>, memref<48771072xf32>, index) -> ()
    func.call @conv_epilogue_7(%s80, %s37, %c48771072) {kcert.stage = "s43_archived_conv_tf32_1"} : (memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @cat_2(%s79, %s80, %s81, %c97542144) {kcert.stage = "s45_archived_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv2d_9(%s81, %s38, %s82, %c4096) {kcert.stage = "s46_archived_conv_tf32_0"} : (memref<97542144xf32>, memref<24576xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv_epilogue_8(%s82, %s39, %c16257024) {kcert.stage = "s46_archived_conv_tf32_1"} : (memref<16257024xf32>, memref<64xf32>, index) -> ()
    func.call @conv_weight_replicate_3(%s40, %ws_conv_wrep_1048576_s48, %c1048576) {kcert.stage = "s48_archived_conv_grouped_gemm_0"} : (memref<16384xf32>, memref<1048576xf32>, index) -> ()
    func.call @conv_grouped_gemm_3(%ws_conv_wrep_1048576_s48, %s82, %s83, %c16384, %c3969, %c64) {kcert.stage = "s48_archived_conv_grouped_gemm_1"} : (memref<1048576xf32>, memref<16257024xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_epilogue_9(%s83, %s41, %c65028096) {kcert.stage = "s48_archived_conv_grouped_gemm_2"} : (memref<65028096xf32>, memref<256xf32>, index) -> ()
    func.call @conv2d_10(%s82, %s42, %s84, %c16384) {kcert.stage = "s50_nchw_conv_0"} : (memref<16257024xf32>, memref<147456xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_9(%s84, %s43, %c65028096) {kcert.stage = "s50_nchw_conv_1"} : (memref<65028096xf32>, memref<256xf32>, index) -> ()
    func.call @cat_3(%s83, %s84, %s85, %c130056192) {kcert.stage = "s52_archived_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @pool_1(%s85, %s86, %c32768) {kcert.stage = "s53_archived_pool"} : (memref<130056192xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv2d_11(%s86, %s44, %s88, %c4096) {kcert.stage = "s54_archived_conv_tf32_0"} : (memref<31490048xf32>, memref<32768xf32>, memref<3936256xf32>, index) -> ()
    func.call @conv_epilogue_10(%s88, %s45, %c3936256) {kcert.stage = "s54_archived_conv_tf32_1"} : (memref<3936256xf32>, memref<64xf32>, index) -> ()
    func.call @to_nhwc(%s88, %ws_nhwc_s88_v1, %c61504) {kcert.stage = "s56_nhwc_conv_0"} : (memref<3936256xf32>, memref<3936256xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_nhwc_s88_v1, %s46, %s89, %s47, %c61504, %c256, %c64) {kcert.stage = "s56_nhwc_conv_1"} : (memref<3936256xf32>, memref<16384xf32>, memref<15745024xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @conv2d_12(%s88, %s48, %s90, %c16384) {kcert.stage = "s58_nchw_conv_0"} : (memref<3936256xf32>, memref<147456xf32>, memref<15745024xf32>, index) -> ()
    func.call @conv_epilogue_11(%s90, %s49, %c15745024) {kcert.stage = "s58_nchw_conv_1"} : (memref<15745024xf32>, memref<256xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s89, %ws_nchw_s89_v2, %c15745024) {kcert.stage = "s60_archived_cat_0"} : (memref<15745024xf32>, memref<15745024xf32>, index) -> ()
    func.call @cat_4(%ws_nchw_s89_v2, %s90, %s91, %c31490048) {kcert.stage = "s60_archived_cat_1"} : (memref<15745024xf32>, memref<15745024xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv_im2col(%s91, %ws_conv_col_31522816_s61, %c31522816) {kcert.stage = "s61_archived_conv_gemm_0"} : (memref<31490048xf32>, memref<31522816xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_31522816_s61, %s50, %ws_conv_part_61568000_s61, %c61568, %c1000, %c512) {kcert.stage = "s61_archived_conv_gemm_1"} : (memref<31522816xf32>, memref<512000xf32>, memref<61568000xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_61568000_s61, %s92, %s51, %c61504000) {kcert.stage = "s61_archived_conv_gemm_2"} : (memref<61568000xf32>, memref<61504000xf32>, memref<1000xf32>, index) -> ()
    func.call @pool_2(%s92, %s93, %c64) {kcert.stage = "s63_archived_pool"} : (memref<61504000xf32>, memref<64000xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<50331648xf32>, %weight: memref<14112xf32>, %output: memref<393271296xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 262144 : index
    %batch_stride = arith.constant 786432 : index
    %out_length = arith.constant 64009 : index
    %terms = arith.constant 147 : index
    %taps = arith.constant 49 : index
    %kernel_w = arith.constant 7 : index
    %out_w = arith.constant 253 : index
    %stride_h = arith.constant 512 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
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
          %ch = arith.addi %scaled_h, %kh : index
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<50331648xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<14112xf32>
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
        memref.store %sum, %output[%out_index] : memref<393271296xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<393271296xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64009 = arith.constant 64009 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<393271296xf32>
      %plane = arith.divui %i, %c64009 : index
      %channel = arith.remui %plane, %c96 : index
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<393271296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<393271296xf32>, %output: memref<97542144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 253 : index
    %width = arith.constant 253 : index
    %plane = arith.constant 64009 : index
    %outputs = arith.constant 15876 : index
    %inner = arith.constant 15876 : index
    %outer_pitch = arith.constant 64009 : index
    %output_width = arith.constant 126 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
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
          %row_base = arith.muli %y, %width : index
          %local = arith.addi %row_base, %x : index
          %address = arith.addi %base, %local : index
          %loaded = memref.load %input[%address] : memref<393271296xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<97542144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate(%input: memref<1536xf32>, %output: memref<98304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1536 = arith.constant 1536 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c1536 : index
      %v = memref.load %input[%src] : memref<1536xf32>
      memref.store %v, %output[%i] : memref<98304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<98304xf32>, %b: memref<97542144xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 1524096 : index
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
          %av = memref.load %a[%a_index] : memref<98304xf32>
          %bv = memref.load %b[%b_index] : memref<97542144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_0(%output: memref<16257024xf32>, %bias: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<16257024xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c16 : index
      %bv = memref.load %bias[%channel] : memref<16xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<16257024xf32>, %weight: memref<1024xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 15876 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 16 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 126 : index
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
          %x = memref.load %input[%address] : memref<16257024xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1024xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_1(%output: memref<65028096xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<65028096xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<16257024xf32>, %weight: memref<9216xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 15876 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 144 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 126 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 126 : index
    %extent_h = arith.constant 126 : index
    %shift_h = arith.constant 125 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 126 : index
    %extent_w = arith.constant 126 : index
    %shift_w = arith.constant 125 : index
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
          %x = memref.load %input[%address] : memref<16257024xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<9216xf32>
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
        memref.store %sum, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat(%in_0: memref<65028096xf32>, %in_1: memref<65028096xf32>, %output: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2032128 = arith.constant 2032128 : index
    %c15876 = arith.constant 15876 : index
    %c128 = arith.constant 128 : index
    %c64 = arith.constant 64 : index
    %c1016064 = arith.constant 1016064 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2032128 : index
      %cr = arith.divui %i, %c15876 : index
      %c = arith.remui %cr, %c128 : index
      %r = arith.remui %i, %c15876 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c64 : index
      %cb0 = arith.muli %lc0, %c15876 : index
      %qb0 = arith.muli %q, %c1016064 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<65028096xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c64 : index
      %cb1 = arith.muli %lc1, %c15876 : index
      %qb1 = arith.muli %q, %c1016064 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<65028096xf32>
      %lt0 = arith.cmpi ult, %c, %c64 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_0(%input: memref<2048xf32>, %output: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c2048 : index
      %v = memref.load %input[%src] : memref<2048xf32>
      memref.store %v, %output[%i] : memref<131072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<131072xf32>, %b: memref<130056192xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 2032128 : index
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
          %av = memref.load %a[%a_index] : memref<131072xf32>
          %bv = memref.load %b[%b_index] : memref<130056192xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_2(%input: memref<130056192xf32>, %weight: memref<4096xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 15876 : index
    %batch_stride = arith.constant 2032128 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 126 : index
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
          %x = memref.load %input[%address] : memref<130056192xf32>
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
        memref.store %sum, %output[%out_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_2(%output: memref<32514048xf32>, %bias: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<32514048xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c32 : index
      %bv = memref.load %bias[%channel] : memref<32xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<32514048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched(%a: memref<4096xf32>, %b: memref<32514048xf32>, %c: memref<130056192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 508032 : index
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
          %av = memref.load %a[%a_index] : memref<4096xf32>
          %bv = memref.load %b[%b_index] : memref<32514048xf32>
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
        memref.store %dot, %c[%c_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_3(%output: memref<130056192xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<130056192xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<32514048xf32>, %weight: memref<36864xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 15876 : index
    %batch_stride = arith.constant 508032 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 288 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 126 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 126 : index
    %extent_h = arith.constant 126 : index
    %shift_h = arith.constant 125 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 126 : index
    %extent_w = arith.constant 126 : index
    %shift_w = arith.constant 125 : index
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
          %x = memref.load %input[%address] : memref<32514048xf32>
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
        memref.store %sum, %output[%out_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_0(%in_0: memref<130056192xf32>, %in_1: memref<130056192xf32>, %output: memref<260112384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4064256 = arith.constant 4064256 : index
    %c15876 = arith.constant 15876 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c2032128 = arith.constant 2032128 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c4064256 : index
      %cr = arith.divui %i, %c15876 : index
      %c = arith.remui %cr, %c256 : index
      %r = arith.remui %i, %c15876 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c15876 : index
      %qb0 = arith.muli %q, %c2032128 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<130056192xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c128 : index
      %cb1 = arith.muli %lc1, %c15876 : index
      %qb1 = arith.muli %q, %c2032128 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<130056192xf32>
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<260112384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<260112384xf32>, %output: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 126 : index
    %width = arith.constant 126 : index
    %plane = arith.constant 15876 : index
    %outputs = arith.constant 3969 : index
    %inner = arith.constant 3969 : index
    %outer_pitch = arith.constant 15876 : index
    %output_width = arith.constant 63 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 126 : index
    %bias_w = arith.constant 126 : index
    %twice_height = arith.constant 252 : index
    %twice_width = arith.constant 252 : index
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
          %loaded = memref.load %input[%address] : memref<260112384xf32>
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
        memref.store %result, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_4(%input: memref<65028096xf32>, %weight: memref<8192xf32>, %output: memref<8128512xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 1016064 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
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
          %x = memref.load %input[%address] : memref<65028096xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<8192xf32>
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
        memref.store %sum, %output[%out_index] : memref<8128512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_4(%output: memref<8128512xf32>, %bias: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<8128512xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c32 : index
      %bv = memref.load %bias[%channel] : memref<32xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<8128512xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_1(%input: memref<4096xf32>, %output: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c4096 : index
      %v = memref.load %input[%src] : memref<4096xf32>
      memref.store %v, %output[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_1(%a: memref<262144xf32>, %b: memref<8128512xf32>, %c: memref<32514048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 127008 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<8128512xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_5(%output: memref<32514048xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<32514048xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<32514048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_5(%input: memref<8128512xf32>, %weight: memref<36864xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 127008 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 288 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 63 : index
    %shift_h = arith.constant 62 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 63 : index
    %extent_w = arith.constant 63 : index
    %shift_w = arith.constant 62 : index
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
          %x = memref.load %input[%address] : memref<8128512xf32>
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
        memref.store %sum, %output[%out_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_1(%in_0: memref<32514048xf32>, %in_1: memref<32514048xf32>, %output: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1016064 = arith.constant 1016064 : index
    %c3969 = arith.constant 3969 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c508032 = arith.constant 508032 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1016064 : index
      %cr = arith.divui %i, %c3969 : index
      %c = arith.remui %cr, %c256 : index
      %r = arith.remui %i, %c3969 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c3969 : index
      %qb0 = arith.muli %q, %c508032 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<32514048xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c128 : index
      %cb1 = arith.muli %lc1, %c3969 : index
      %qb1 = arith.muli %q, %c508032 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<32514048xf32>
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_6(%input: memref<65028096xf32>, %weight: memref<12288xf32>, %output: memref<12192768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 48 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 1016064 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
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
          %x = memref.load %input[%address] : memref<65028096xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<12288xf32>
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
        memref.store %sum, %output[%out_index] : memref<12192768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_6(%output: memref<12192768xf32>, %bias: memref<48xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c48 = arith.constant 48 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<12192768xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c48 : index
      %bv = memref.load %bias[%channel] : memref<48xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<12192768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_2(%input: memref<9216xf32>, %output: memref<589824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9216 = arith.constant 9216 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c9216 : index
      %v = memref.load %input[%src] : memref<9216xf32>
      memref.store %v, %output[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_2(%a: memref<589824xf32>, %b: memref<12192768xf32>, %c: memref<48771072xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 48 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 192 : index
    %sb = arith.constant 190512 : index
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
          %av = memref.load %a[%a_index] : memref<589824xf32>
          %bv = memref.load %b[%b_index] : memref<12192768xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<48771072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_7(%output: memref<48771072xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<48771072xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c192 : index
      %bv = memref.load %bias[%channel] : memref<192xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<48771072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_7(%input: memref<12192768xf32>, %weight: memref<82944xf32>, %output: memref<48771072xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 192 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 190512 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 432 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 63 : index
    %shift_h = arith.constant 62 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 63 : index
    %extent_w = arith.constant 63 : index
    %shift_w = arith.constant 62 : index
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
          %x = memref.load %input[%address] : memref<12192768xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<82944xf32>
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
        memref.store %sum, %output[%out_index] : memref<48771072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_2(%in_0: memref<48771072xf32>, %in_1: memref<48771072xf32>, %output: memref<97542144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1524096 = arith.constant 1524096 : index
    %c3969 = arith.constant 3969 : index
    %c384 = arith.constant 384 : index
    %c192 = arith.constant 192 : index
    %c762048 = arith.constant 762048 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1524096 : index
      %cr = arith.divui %i, %c3969 : index
      %c = arith.remui %cr, %c384 : index
      %r = arith.remui %i, %c3969 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c192 : index
      %cb0 = arith.muli %lc0, %c3969 : index
      %qb0 = arith.muli %q, %c762048 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<48771072xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c192 : index
      %cb1 = arith.muli %lc1, %c3969 : index
      %qb1 = arith.muli %q, %c762048 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<48771072xf32>
      %lt0 = arith.cmpi ult, %c, %c192 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<97542144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_8(%input: memref<97542144xf32>, %weight: memref<18432xf32>, %output: memref<12192768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 48 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 1524096 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 384 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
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
          %x = memref.load %input[%address] : memref<97542144xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<18432xf32>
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
        memref.store %sum, %output[%out_index] : memref<12192768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_9(%input: memref<97542144xf32>, %weight: memref<24576xf32>, %output: memref<16257024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 1524096 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 384 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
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
          %x = memref.load %input[%address] : memref<97542144xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<24576xf32>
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
        memref.store %sum, %output[%out_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_8(%output: memref<16257024xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<16257024xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_3(%input: memref<16384xf32>, %output: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c16384 : index
      %v = memref.load %input[%src] : memref<16384xf32>
      memref.store %v, %output[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_3(%a: memref<1048576xf32>, %b: memref<16257024xf32>, %c: memref<65028096xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 254016 : index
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
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<16257024xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_9(%output: memref<65028096xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<65028096xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_10(%input: memref<16257024xf32>, %weight: memref<147456xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 63 : index
    %shift_h = arith.constant 62 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 63 : index
    %extent_w = arith.constant 63 : index
    %shift_w = arith.constant 62 : index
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
          %x = memref.load %input[%address] : memref<16257024xf32>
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
        memref.store %sum, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_3(%in_0: memref<65028096xf32>, %in_1: memref<65028096xf32>, %output: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2032128 = arith.constant 2032128 : index
    %c3969 = arith.constant 3969 : index
    %c512 = arith.constant 512 : index
    %c256 = arith.constant 256 : index
    %c1016064 = arith.constant 1016064 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2032128 : index
      %cr = arith.divui %i, %c3969 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c3969 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c3969 : index
      %qb0 = arith.muli %q, %c1016064 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<65028096xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c256 : index
      %cb1 = arith.muli %lc1, %c3969 : index
      %qb1 = arith.muli %q, %c1016064 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<65028096xf32>
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_1(%input: memref<130056192xf32>, %output: memref<31490048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 63 : index
    %width = arith.constant 63 : index
    %plane = arith.constant 3969 : index
    %outputs = arith.constant 961 : index
    %inner = arith.constant 961 : index
    %outer_pitch = arith.constant 3969 : index
    %output_width = arith.constant 31 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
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
          %row_base = arith.muli %y, %width : index
          %local = arith.addi %row_base, %x : index
          %address = arith.addi %base, %local : index
          %loaded = memref.load %input[%address] : memref<130056192xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<31490048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_11(%input: memref<31490048xf32>, %weight: memref<32768xf32>, %output: memref<3936256xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 961 : index
    %batch_stride = arith.constant 492032 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 31 : index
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
          %x = memref.load %input[%address] : memref<31490048xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<32768xf32>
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
        memref.store %sum, %output[%out_index] : memref<3936256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_10(%output: memref<3936256xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<3936256xf32>
      %plane = arith.divui %i, %c961 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<3936256xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<3936256xf32>, %nhwc: memref<3936256xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 961 : index
    %bstride = arith.constant 61504 : index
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
          %x = memref.load %input[%addr] : memref<3936256xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<3936256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_gemm(%a: memref<3936256xf32>, %b: memref<16384xf32>, %c: memref<15745024xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<3936256xf32>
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
        %e_b = memref.load %bias[%column] : memref<256xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<15745024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_12(%input: memref<3936256xf32>, %weight: memref<147456xf32>, %output: memref<15745024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 961 : index
    %batch_stride = arith.constant 61504 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 31 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 31 : index
    %extent_h = arith.constant 31 : index
    %shift_h = arith.constant 30 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 31 : index
    %extent_w = arith.constant 31 : index
    %shift_w = arith.constant 30 : index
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
          %x = memref.load %input[%address] : memref<3936256xf32>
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
        memref.store %sum, %output[%out_index] : memref<15745024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_11(%output: memref<15745024xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<15745024xf32>
      %plane = arith.divui %i, %c961 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<15745024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<15745024xf32>, %dst: memref<15745024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 961 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<15745024xf32>
      memref.store %v, %dst[%i] : memref<15745024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_4(%in_0: memref<15745024xf32>, %in_1: memref<15745024xf32>, %output: memref<31490048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c492032 = arith.constant 492032 : index
    %c961 = arith.constant 961 : index
    %c512 = arith.constant 512 : index
    %c256 = arith.constant 256 : index
    %c246016 = arith.constant 246016 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c492032 : index
      %cr = arith.divui %i, %c961 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c961 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c961 : index
      %qb0 = arith.muli %q, %c246016 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<15745024xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c256 : index
      %cb1 = arith.muli %lc1, %c961 : index
      %qb1 = arith.muli %q, %c246016 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<15745024xf32>
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<31490048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col(%input: memref<31490048xf32>, %output: memref<31522816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c64 = arith.constant 64 : index
    %c512 = arith.constant 512 : index
    %c31 = arith.constant 31 : index
    %c1 = arith.constant 1 : index
    %c492032 = arith.constant 492032 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c512 : index
      %bp = arith.divui %i, %c512 : index
      %bq = arith.divui %bp, %c961 : index
      %b = arith.remui %bq, %c64 : index
      %p = arith.remui %bp, %c961 : index
      %oh = arith.divui %p, %c31 : index
      %ow = arith.remui %p, %c31 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c492032 : index
      %chan = arith.muli %icl, %c961 : index
      %rowo = arith.muli %pc_h, %c31 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<31490048xf32>
      memref.store %xl, %output[%i] : memref<31522816xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<31522816xf32>, %b: memref<512000xf32>, %c: memref<61568000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 1000 : index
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
          %av = memref.load %a[%a_index] : memref<31522816xf32>
          %bv = memref.load %b[%b_index] : memref<512000xf32>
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
        memref.store %dot, %c[%c_index] : memref<61568000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<61568000xf32>, %out: memref<61504000xf32>, %bias: memref<1000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c1000 = arith.constant 1000 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c961 : index
      %r = arith.divui %i, %c961 : index
      %channel = arith.remui %r, %c1000 : index
      %b = arith.divui %r, %c1000 : index
      %bp0 = arith.muli %b, %c961 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c1000 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<61568000xf32>
      %bv = memref.load %bias[%channel] : memref<1000xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<61504000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_2(%input: memref<61504000xf32>, %output: memref<64000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 31 : index
    %width = arith.constant 31 : index
    %plane = arith.constant 961 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1000 : index
    %outer_pitch = arith.constant 961000 : index
    %lane_major = arith.constant 31 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x44704000 : f32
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
          %loaded = memref.load %input[%address] : memref<61504000xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<64000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
