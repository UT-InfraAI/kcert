module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s52: memref<50331648xf32>, %s0: memref<14112xf32>, %s1: memref<96xf32>, %ws_nhwc_s54_v1: memref<97542144xf32>, %s2: memref<1536xf32>, %ws_conv_nhwc_krsc_6144_s3: memref<6144xf32>, %s3: memref<16xf32>, %s56: memref<16257024xf32>, %s4: memref<1024xf32>, %s5: memref<64xf32>, %ws_conv_nhwc_col_146313216_s7: memref<146313216xf32>, %s6: memref<9216xf32>, %ws_conv_nhwc_krsc_9216_s7: memref<9216xf32>, %s7: memref<64xf32>, %s59: memref<130056192xf32>, %s8: memref<2048xf32>, %ws_conv_nhwc_krsc_8192_s10: memref<8192xf32>, %s9: memref<16xf32>, %s60: memref<16257024xf32>, %s10: memref<1024xf32>, %s11: memref<64xf32>, %ws_conv_nhwc_col_146313216_s14: memref<146313216xf32>, %s12: memref<9216xf32>, %ws_conv_nhwc_krsc_9216_s14: memref<9216xf32>, %s13: memref<64xf32>, %s63: memref<130056192xf32>, %s14: memref<4096xf32>, %ws_conv_nhwc_krsc_8192_s17: memref<8192xf32>, %s15: memref<32xf32>, %s64: memref<32514048xf32>, %s16: memref<4096xf32>, %s17: memref<128xf32>, %ws_conv_nhwc_col_292626432_s21: memref<292626432xf32>, %s18: memref<36864xf32>, %ws_conv_nhwc_krsc_36864_s21: memref<36864xf32>, %s19: memref<128xf32>, %s68: memref<65028096xf32>, %s20: memref<8192xf32>, %ws_conv_nhwc_krsc_16384_s25: memref<16384xf32>, %s21: memref<32xf32>, %s70: memref<8128512xf32>, %s22: memref<4096xf32>, %s23: memref<128xf32>, %ws_conv_nhwc_col_73156608_s29: memref<73156608xf32>, %s24: memref<36864xf32>, %ws_conv_nhwc_krsc_36864_s29: memref<36864xf32>, %s25: memref<128xf32>, %s73: memref<65028096xf32>, %s26: memref<12288xf32>, %ws_conv_nhwc_krsc_16384_s32: memref<16384xf32>, %s27: memref<48xf32>, %s74: memref<12192768xf32>, %s28: memref<9216xf32>, %s29: memref<192xf32>, %ws_conv_nhwc_col_109734912_s36: memref<109734912xf32>, %s30: memref<82944xf32>, %ws_conv_nhwc_krsc_82944_s36: memref<82944xf32>, %s31: memref<192xf32>, %s77: memref<97542144xf32>, %s32: memref<18432xf32>, %ws_conv_nhwc_krsc_24576_s39: memref<24576xf32>, %s33: memref<48xf32>, %s78: memref<12192768xf32>, %s34: memref<9216xf32>, %s35: memref<192xf32>, %ws_conv_nhwc_col_109734912_s43: memref<109734912xf32>, %s36: memref<82944xf32>, %ws_conv_nhwc_krsc_82944_s43: memref<82944xf32>, %s37: memref<192xf32>, %s81: memref<97542144xf32>, %s38: memref<24576xf32>, %s39: memref<64xf32>, %s82: memref<16257024xf32>, %s40: memref<16384xf32>, %s41: memref<256xf32>, %ws_conv_nhwc_col_146313216_s50: memref<146313216xf32>, %s42: memref<147456xf32>, %ws_conv_nhwc_krsc_147456_s50: memref<147456xf32>, %s43: memref<256xf32>, %s86: memref<31490048xf32>, %s44: memref<32768xf32>, %s45: memref<64xf32>, %s88: memref<3936256xf32>, %s46: memref<16384xf32>, %s47: memref<256xf32>, %ws_conv_nhwc_col_35426304_s58: memref<35426304xf32>, %s48: memref<147456xf32>, %ws_conv_nhwc_krsc_147456_s58: memref<147456xf32>, %s49: memref<256xf32>, %s91: memref<31490048xf32>, %s50: memref<512000xf32>, %s51: memref<1000xf32>, %s93: memref<64000xf32>) {
    %c6144 = arith.constant 6144 : index
    %c393271296 = arith.constant 393271296 : index
    %c1016064 = arith.constant 1016064 : index
    %c64 = arith.constant 64 : index
    %c96 = arith.constant 96 : index
    %c16257024 = arith.constant 16257024 : index
    %c16 = arith.constant 16 : index
    %c65028096 = arith.constant 65028096 : index
    %c146313216 = arith.constant 146313216 : index
    %c9216 = arith.constant 9216 : index
    %c144 = arith.constant 144 : index
    %c130056192 = arith.constant 130056192 : index
    %c8192 = arith.constant 8192 : index
    %c128 = arith.constant 128 : index
    %c32514048 = arith.constant 32514048 : index
    %c32 = arith.constant 32 : index
    %c292626432 = arith.constant 292626432 : index
    %c36864 = arith.constant 36864 : index
    %c288 = arith.constant 288 : index
    %c260112384 = arith.constant 260112384 : index
    %c16384 = arith.constant 16384 : index
    %c254016 = arith.constant 254016 : index
    %c256 = arith.constant 256 : index
    %c8128512 = arith.constant 8128512 : index
    %c73156608 = arith.constant 73156608 : index
    %c12192768 = arith.constant 12192768 : index
    %c192 = arith.constant 192 : index
    %c48 = arith.constant 48 : index
    %c109734912 = arith.constant 109734912 : index
    %c82944 = arith.constant 82944 : index
    %c432 = arith.constant 432 : index
    %c97542144 = arith.constant 97542144 : index
    %c24576 = arith.constant 24576 : index
    %c384 = arith.constant 384 : index
    %c147456 = arith.constant 147456 : index
    %c576 = arith.constant 576 : index
    %c31490048 = arith.constant 31490048 : index
    %c61504 = arith.constant 61504 : index
    %c512 = arith.constant 512 : index
    %c3936256 = arith.constant 3936256 : index
    %c35426304 = arith.constant 35426304 : index
    %c1000 = arith.constant 1000 : index
    %c61504000 = arith.constant 61504000 : index
    %s53 = memref.alloc() : memref<393271296xf32>
    %s54 = memref.alloc() : memref<97542144xf32>
    %ws_conv_nhwc_part_65028096_s3 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_part_65028096_s5 = memref.alloc() : memref<65028096xf32>
    %s57 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_part_65028096_s7 = memref.alloc() : memref<65028096xf32>
    %s58 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_part_65028096_s10 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_part_65028096_s12 = memref.alloc() : memref<65028096xf32>
    %s61 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_part_65028096_s14 = memref.alloc() : memref<65028096xf32>
    %s62 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_part_65028096_s17 = memref.alloc() : memref<65028096xf32>
    %s65 = memref.alloc() : memref<130056192xf32>
    %s66 = memref.alloc() : memref<130056192xf32>
    %s67 = memref.alloc() : memref<260112384xf32>
    %ws_conv_nhwc_part_16257024_s25 = memref.alloc() : memref<16257024xf32>
    %s71 = memref.alloc() : memref<32514048xf32>
    %s72 = memref.alloc() : memref<32514048xf32>
    %ws_conv_nhwc_part_16257024_s32 = memref.alloc() : memref<16257024xf32>
    %s75 = memref.alloc() : memref<48771072xf32>
    %s76 = memref.alloc() : memref<48771072xf32>
    %ws_conv_nhwc_part_16257024_s39 = memref.alloc() : memref<16257024xf32>
    %s79 = memref.alloc() : memref<48771072xf32>
    %s80 = memref.alloc() : memref<48771072xf32>
    %ws_conv_nhwc_part_16257024_s46 = memref.alloc() : memref<16257024xf32>
    %s83 = memref.alloc() : memref<65028096xf32>
    %s84 = memref.alloc() : memref<65028096xf32>
    %s85 = memref.alloc() : memref<130056192xf32>
    %ws_conv_nhwc_part_3936256_s54 = memref.alloc() : memref<3936256xf32>
    %s89 = memref.alloc() : memref<15745024xf32>
    %s90 = memref.alloc() : memref<15745024xf32>
    %s92 = memref.alloc() : memref<61504000xf32>
    %ws_nchw_s92_v2 = memref.alloc() : memref<61504000xf32>
    func.call @conv2d(%s52, %s0, %s53, %c6144) {kcert.stage = "s0_nchw_conv_0"} : (memref<50331648xf32>, memref<14112xf32>, memref<393271296xf32>, index) -> ()
    func.call @conv_epilogue(%s53, %s1, %c393271296) {kcert.stage = "s0_nchw_conv_1"} : (memref<393271296xf32>, memref<96xf32>, index) -> ()
    func.call @pool(%s53, %s54, %c6144) {kcert.stage = "s2_archived_pool"} : (memref<393271296xf32>, memref<97542144xf32>, index) -> ()
    func.call @to_nhwc(%s54, %ws_nhwc_s54_v1, %c1016064) {kcert.stage = "s3_nhwc_conv_0"} : (memref<97542144xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_krsc(%s2, %ws_conv_nhwc_krsc_6144_s3, %c6144) {kcert.stage = "s3_nhwc_conv_1"} : (memref<1536xf32>, memref<6144xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_nhwc_s54_v1, %ws_conv_nhwc_krsc_6144_s3, %ws_conv_nhwc_part_65028096_s3, %c1016064, %c64, %c96) {kcert.stage = "s3_nhwc_conv_2"} : (memref<97542144xf32>, memref<6144xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_65028096_s3, %s3, %s56, %c16257024) {kcert.stage = "s3_nhwc_conv_3"} : (memref<65028096xf32>, memref<16xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%s56, %s4, %ws_conv_nhwc_part_65028096_s5, %c1016064, %c64, %c16) {kcert.stage = "s5_nhwc_conv_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_65028096_s5, %s5, %s57, %c65028096) {kcert.stage = "s5_nhwc_conv_1"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_im2col(%s56, %ws_conv_nhwc_col_146313216_s7, %c146313216) {kcert.stage = "s7_nhwc_conv_0"} : (memref<16257024xf32>, memref<146313216xf32>, index) -> ()
    func.call @conv_krsc_0(%s6, %ws_conv_nhwc_krsc_9216_s7, %c9216) {kcert.stage = "s7_nhwc_conv_1"} : (memref<9216xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%ws_conv_nhwc_col_146313216_s7, %ws_conv_nhwc_krsc_9216_s7, %ws_conv_nhwc_part_65028096_s7, %c1016064, %c64, %c144) {kcert.stage = "s7_nhwc_conv_2"} : (memref<146313216xf32>, memref<9216xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_65028096_s7, %s7, %s58, %c65028096) {kcert.stage = "s7_nhwc_conv_3"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_cat(%s57, %s58, %s59, %c130056192) {kcert.stage = "s9_nhwc_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_krsc_1(%s8, %ws_conv_nhwc_krsc_8192_s10, %c8192) {kcert.stage = "s10_nhwc_conv_0"} : (memref<2048xf32>, memref<8192xf32>, index) -> ()
    func.call @conv_nhwc_gemm_2(%s59, %ws_conv_nhwc_krsc_8192_s10, %ws_conv_nhwc_part_65028096_s10, %c1016064, %c64, %c128) {kcert.stage = "s10_nhwc_conv_1"} : (memref<130056192xf32>, memref<8192xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_65028096_s10, %s9, %s60, %c16257024) {kcert.stage = "s10_nhwc_conv_2"} : (memref<65028096xf32>, memref<16xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%s60, %s10, %ws_conv_nhwc_part_65028096_s12, %c1016064, %c64, %c16) {kcert.stage = "s12_nhwc_conv_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_65028096_s12, %s11, %s61, %c65028096) {kcert.stage = "s12_nhwc_conv_1"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_im2col(%s60, %ws_conv_nhwc_col_146313216_s14, %c146313216) {kcert.stage = "s14_nhwc_conv_0"} : (memref<16257024xf32>, memref<146313216xf32>, index) -> ()
    func.call @conv_krsc_0(%s12, %ws_conv_nhwc_krsc_9216_s14, %c9216) {kcert.stage = "s14_nhwc_conv_1"} : (memref<9216xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%ws_conv_nhwc_col_146313216_s14, %ws_conv_nhwc_krsc_9216_s14, %ws_conv_nhwc_part_65028096_s14, %c1016064, %c64, %c144) {kcert.stage = "s14_nhwc_conv_2"} : (memref<146313216xf32>, memref<9216xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_65028096_s14, %s13, %s62, %c65028096) {kcert.stage = "s14_nhwc_conv_3"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_cat(%s61, %s62, %s63, %c130056192) {kcert.stage = "s16_nhwc_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_krsc_2(%s14, %ws_conv_nhwc_krsc_8192_s17, %c8192) {kcert.stage = "s17_nhwc_conv_0"} : (memref<4096xf32>, memref<8192xf32>, index) -> ()
    func.call @conv_nhwc_gemm_2(%s63, %ws_conv_nhwc_krsc_8192_s17, %ws_conv_nhwc_part_65028096_s17, %c1016064, %c64, %c128) {kcert.stage = "s17_nhwc_conv_1"} : (memref<130056192xf32>, memref<8192xf32>, memref<65028096xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_65028096_s17, %s15, %s64, %c32514048) {kcert.stage = "s17_nhwc_conv_2"} : (memref<65028096xf32>, memref<32xf32>, memref<32514048xf32>, index) -> ()
    func.call @conv_nhwc_gemm_3(%s64, %s16, %s65, %s17, %c1016064, %c128, %c32) {kcert.stage = "s19_nhwc_conv"} : (memref<32514048xf32>, memref<4096xf32>, memref<130056192xf32>, memref<128xf32>, index, index, index) -> ()
    func.call @nhwc_im2col_0(%s64, %ws_conv_nhwc_col_292626432_s21, %c292626432) {kcert.stage = "s21_nhwc_conv_0"} : (memref<32514048xf32>, memref<292626432xf32>, index) -> ()
    func.call @conv_krsc_3(%s18, %ws_conv_nhwc_krsc_36864_s21, %c36864) {kcert.stage = "s21_nhwc_conv_1"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv_nhwc_gemm_4(%ws_conv_nhwc_col_292626432_s21, %ws_conv_nhwc_krsc_36864_s21, %s66, %s19, %c1016064, %c128, %c288) {kcert.stage = "s21_nhwc_conv_2"} : (memref<292626432xf32>, memref<36864xf32>, memref<130056192xf32>, memref<128xf32>, index, index, index) -> ()
    func.call @nhwc_cat_0(%s65, %s66, %s67, %c260112384) {kcert.stage = "s23_nhwc_cat"} : (memref<130056192xf32>, memref<130056192xf32>, memref<260112384xf32>, index) -> ()
    func.call @nhwc_max_pool(%s67, %s68, %c65028096) {kcert.stage = "s24_nhwc_max_pool"} : (memref<260112384xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_krsc_4(%s20, %ws_conv_nhwc_krsc_16384_s25, %c16384) {kcert.stage = "s25_nhwc_conv_0"} : (memref<8192xf32>, memref<16384xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s68, %ws_conv_nhwc_krsc_16384_s25, %ws_conv_nhwc_part_16257024_s25, %c254016, %c64, %c256) {kcert.stage = "s25_nhwc_conv_1"} : (memref<65028096xf32>, memref<16384xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_part_16257024_s25, %s21, %s70, %c8128512) {kcert.stage = "s25_nhwc_conv_2"} : (memref<16257024xf32>, memref<32xf32>, memref<8128512xf32>, index) -> ()
    func.call @conv_nhwc_gemm_6(%s70, %s22, %s71, %s23, %c254016, %c128, %c32) {kcert.stage = "s27_nhwc_conv"} : (memref<8128512xf32>, memref<4096xf32>, memref<32514048xf32>, memref<128xf32>, index, index, index) -> ()
    func.call @nhwc_im2col_1(%s70, %ws_conv_nhwc_col_73156608_s29, %c73156608) {kcert.stage = "s29_nhwc_conv_0"} : (memref<8128512xf32>, memref<73156608xf32>, index) -> ()
    func.call @conv_krsc_3(%s24, %ws_conv_nhwc_krsc_36864_s29, %c36864) {kcert.stage = "s29_nhwc_conv_1"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv_nhwc_gemm_7(%ws_conv_nhwc_col_73156608_s29, %ws_conv_nhwc_krsc_36864_s29, %s72, %s25, %c254016, %c128, %c288) {kcert.stage = "s29_nhwc_conv_2"} : (memref<73156608xf32>, memref<36864xf32>, memref<32514048xf32>, memref<128xf32>, index, index, index) -> ()
    func.call @nhwc_cat_1(%s71, %s72, %s73, %c65028096) {kcert.stage = "s31_nhwc_cat"} : (memref<32514048xf32>, memref<32514048xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_krsc_5(%s26, %ws_conv_nhwc_krsc_16384_s32, %c16384) {kcert.stage = "s32_nhwc_conv_0"} : (memref<12288xf32>, memref<16384xf32>, index) -> ()
    func.call @conv_nhwc_gemm_5(%s73, %ws_conv_nhwc_krsc_16384_s32, %ws_conv_nhwc_part_16257024_s32, %c254016, %c64, %c256) {kcert.stage = "s32_nhwc_conv_1"} : (memref<65028096xf32>, memref<16384xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_16257024_s32, %s27, %s74, %c12192768) {kcert.stage = "s32_nhwc_conv_2"} : (memref<16257024xf32>, memref<48xf32>, memref<12192768xf32>, index) -> ()
    func.call @conv_nhwc_gemm_8(%s74, %s28, %s75, %s29, %c254016, %c192, %c48) {kcert.stage = "s34_nhwc_conv"} : (memref<12192768xf32>, memref<9216xf32>, memref<48771072xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @nhwc_im2col_2(%s74, %ws_conv_nhwc_col_109734912_s36, %c109734912) {kcert.stage = "s36_nhwc_conv_0"} : (memref<12192768xf32>, memref<109734912xf32>, index) -> ()
    func.call @conv_krsc_6(%s30, %ws_conv_nhwc_krsc_82944_s36, %c82944) {kcert.stage = "s36_nhwc_conv_1"} : (memref<82944xf32>, memref<82944xf32>, index) -> ()
    func.call @conv_nhwc_gemm_9(%ws_conv_nhwc_col_109734912_s36, %ws_conv_nhwc_krsc_82944_s36, %s76, %s31, %c254016, %c192, %c432) {kcert.stage = "s36_nhwc_conv_2"} : (memref<109734912xf32>, memref<82944xf32>, memref<48771072xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @nhwc_cat_2(%s75, %s76, %s77, %c97542144) {kcert.stage = "s38_nhwc_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_krsc_7(%s32, %ws_conv_nhwc_krsc_24576_s39, %c24576) {kcert.stage = "s39_nhwc_conv_0"} : (memref<18432xf32>, memref<24576xf32>, index) -> ()
    func.call @conv_nhwc_gemm_10(%s77, %ws_conv_nhwc_krsc_24576_s39, %ws_conv_nhwc_part_16257024_s39, %c254016, %c64, %c384) {kcert.stage = "s39_nhwc_conv_1"} : (memref<97542144xf32>, memref<24576xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_part_16257024_s39, %s33, %s78, %c12192768) {kcert.stage = "s39_nhwc_conv_2"} : (memref<16257024xf32>, memref<48xf32>, memref<12192768xf32>, index) -> ()
    func.call @conv_nhwc_gemm_8(%s78, %s34, %s79, %s35, %c254016, %c192, %c48) {kcert.stage = "s41_nhwc_conv"} : (memref<12192768xf32>, memref<9216xf32>, memref<48771072xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @nhwc_im2col_2(%s78, %ws_conv_nhwc_col_109734912_s43, %c109734912) {kcert.stage = "s43_nhwc_conv_0"} : (memref<12192768xf32>, memref<109734912xf32>, index) -> ()
    func.call @conv_krsc_6(%s36, %ws_conv_nhwc_krsc_82944_s43, %c82944) {kcert.stage = "s43_nhwc_conv_1"} : (memref<82944xf32>, memref<82944xf32>, index) -> ()
    func.call @conv_nhwc_gemm_9(%ws_conv_nhwc_col_109734912_s43, %ws_conv_nhwc_krsc_82944_s43, %s80, %s37, %c254016, %c192, %c432) {kcert.stage = "s43_nhwc_conv_2"} : (memref<109734912xf32>, memref<82944xf32>, memref<48771072xf32>, memref<192xf32>, index, index, index) -> ()
    func.call @nhwc_cat_2(%s79, %s80, %s81, %c97542144) {kcert.stage = "s45_nhwc_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_nhwc_gemm_10(%s81, %s38, %ws_conv_nhwc_part_16257024_s46, %c254016, %c64, %c384) {kcert.stage = "s46_nhwc_conv_0"} : (memref<97542144xf32>, memref<24576xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_4(%ws_conv_nhwc_part_16257024_s46, %s39, %s82, %c16257024) {kcert.stage = "s46_nhwc_conv_1"} : (memref<16257024xf32>, memref<64xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv_nhwc_gemm_11(%s82, %s40, %s83, %s41, %c254016, %c256, %c64) {kcert.stage = "s48_nhwc_conv"} : (memref<16257024xf32>, memref<16384xf32>, memref<65028096xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @nhwc_im2col_3(%s82, %ws_conv_nhwc_col_146313216_s50, %c146313216) {kcert.stage = "s50_nhwc_conv_0"} : (memref<16257024xf32>, memref<146313216xf32>, index) -> ()
    func.call @conv_krsc_8(%s42, %ws_conv_nhwc_krsc_147456_s50, %c147456) {kcert.stage = "s50_nhwc_conv_1"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @conv_nhwc_gemm_12(%ws_conv_nhwc_col_146313216_s50, %ws_conv_nhwc_krsc_147456_s50, %s84, %s43, %c254016, %c256, %c576) {kcert.stage = "s50_nhwc_conv_2"} : (memref<146313216xf32>, memref<147456xf32>, memref<65028096xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @nhwc_cat_3(%s83, %s84, %s85, %c130056192) {kcert.stage = "s52_nhwc_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @nhwc_max_pool_0(%s85, %s86, %c31490048) {kcert.stage = "s53_nhwc_max_pool"} : (memref<130056192xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv_nhwc_gemm_13(%s86, %s44, %ws_conv_nhwc_part_3936256_s54, %c61504, %c64, %c512) {kcert.stage = "s54_nhwc_conv_0"} : (memref<31490048xf32>, memref<32768xf32>, memref<3936256xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_5(%ws_conv_nhwc_part_3936256_s54, %s45, %s88, %c3936256) {kcert.stage = "s54_nhwc_conv_1"} : (memref<3936256xf32>, memref<64xf32>, memref<3936256xf32>, index) -> ()
    func.call @conv_nhwc_gemm_14(%s88, %s46, %s89, %s47, %c61504, %c256, %c64) {kcert.stage = "s56_nhwc_conv"} : (memref<3936256xf32>, memref<16384xf32>, memref<15745024xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @nhwc_im2col_4(%s88, %ws_conv_nhwc_col_35426304_s58, %c35426304) {kcert.stage = "s58_nhwc_conv_0"} : (memref<3936256xf32>, memref<35426304xf32>, index) -> ()
    func.call @conv_krsc_8(%s48, %ws_conv_nhwc_krsc_147456_s58, %c147456) {kcert.stage = "s58_nhwc_conv_1"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @conv_nhwc_gemm_15(%ws_conv_nhwc_col_35426304_s58, %ws_conv_nhwc_krsc_147456_s58, %s90, %s49, %c61504, %c256, %c576) {kcert.stage = "s58_nhwc_conv_2"} : (memref<35426304xf32>, memref<147456xf32>, memref<15745024xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @nhwc_cat_4(%s89, %s90, %s91, %c31490048) {kcert.stage = "s60_nhwc_cat"} : (memref<15745024xf32>, memref<15745024xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv_nhwc_gemm_16(%s91, %s50, %s92, %s51, %c61504, %c1000, %c512) {kcert.stage = "s61_nhwc_conv"} : (memref<31490048xf32>, memref<512000xf32>, memref<61504000xf32>, memref<1000xf32>, index, index, index) -> ()
    func.call @nhwc_to_nchw(%s92, %ws_nchw_s92_v2, %c61504000) {kcert.stage = "s63_archived_pool_0"} : (memref<61504000xf32>, memref<61504000xf32>, index) -> ()
    func.call @pool_0(%ws_nchw_s92_v2, %s93, %c64) {kcert.stage = "s63_archived_pool_1"} : (memref<61504000xf32>, memref<64000xf32>, index) -> ()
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

  func.func @to_nhwc(%input: memref<97542144xf32>, %nhwc: memref<97542144xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 15876 : index
    %bstride = arith.constant 1524096 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 96 : index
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
          %x = memref.load %input[%addr] : memref<97542144xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<97542144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc(%w: memref<1536xf32>, %out: memref<6144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c24 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c24 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c16 : index
      %oo = arith.remui %o, %c16 : index
      %oi = arith.muli %oo, %c96 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<1536xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<6144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm(%a: memref<97542144xf32>, %b: memref<6144xf32>, %c: memref<65028096xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 96 : index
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
          %av = memref.load %a[%a_index] : memref<97542144xf32>
          %bv = memref.load %b[%b_index] : memref<6144xf32>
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
        memref.store %dot, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<65028096xf32>, %bias: memref<16xf32>, %out: memref<16257024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c4 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<65028096xf32>
      %bv = memref.load %bias[%c] : memref<16xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_0(%a: memref<16257024xf32>, %b: memref<1024xf32>, %c: memref<65028096xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 16 : index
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
          %av = memref.load %a[%a_index] : memref<16257024xf32>
          %bv = memref.load %b[%b_index] : memref<1024xf32>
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
        memref.store %dot, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<65028096xf32>, %bias: memref<64xf32>, %out: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c16 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %v0 = memref.load %w[%i] : memref<65028096xf32>
      %bv = memref.load %bias[%c] : memref<64xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_im2col(%x: memref<16257024xf32>, %col: memref<146313216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c3 = arith.constant 3 : index
    %c126 = arith.constant 126 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c127 = arith.constant 127 : index
    %c125 = arith.constant 125 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c4 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c4 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c126 : index
      %r3 = arith.divui %r2, %c126 : index
      %oy = arith.remui %r3, %c126 : index
      %nb_raw = arith.divui %r3, %c126 : index
      %nb = arith.remui %nb_raw, %c64 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c127 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c125 : index
      %iy = arith.remui %sy, %c126 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c127 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c125 : index
      %ix = arith.remui %sx, %c126 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c126 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c126 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c16 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<16257024xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<146313216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_0(%w: memref<9216xf32>, %out: memref<9216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c4 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c16 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<9216xf32>
      memref.store %wl, %out[%i] : memref<9216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_1(%a: memref<146313216xf32>, %b: memref<9216xf32>, %c: memref<65028096xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 144 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 144 : index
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
          %av = memref.load %a[%a_index] : memref<146313216xf32>
          %bv = memref.load %b[%b_index] : memref<9216xf32>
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
        memref.store %dot, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat(%in_0: memref<65028096xf32>, %in_1: memref<65028096xf32>, %dst: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %ch4 = arith.remui %g4, %c32 : index
      %pix = arith.divui %g4, %c32 : index
      %in_b_0 = arith.cmpi ult, %ch4, %c16 : index
      %lc4_0 = arith.remui %ch4, %c16 : index
      %pb_0 = arith.muli %pix, %c64 : index
      %lcb_0 = arith.muli %lc4_0, %c4 : index
      %base_0 = arith.addi %pb_0, %lcb_0 : index
      %addr_0 = arith.addi %base_0, %l4 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<65028096xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch4, %c16 : index
      %lt_1 = arith.cmpi ult, %ch4, %c32 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh4_1 = arith.addi %ch4, %c0 : index
      %lc4_1 = arith.remui %sh4_1, %c16 : index
      %pb_1 = arith.muli %pix, %c64 : index
      %lcb_1 = arith.muli %lc4_1, %c4 : index
      %base_1 = arith.addi %pb_1, %lcb_1 : index
      %addr_1 = arith.addi %base_1, %l4 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<65028096xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      memref.store %cur_1, %dst[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_1(%w: memref<2048xf32>, %out: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c32 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c32 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c16 : index
      %oo = arith.remui %o, %c16 : index
      %oi = arith.muli %oo, %c128 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<2048xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<8192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_2(%a: memref<130056192xf32>, %b: memref<8192xf32>, %c: memref<65028096xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<130056192xf32>
          %bv = memref.load %b[%b_index] : memref<8192xf32>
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
        memref.store %dot, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc_2(%w: memref<4096xf32>, %out: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %c1 = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c32 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c32 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c32 : index
      %oo = arith.remui %o, %c32 : index
      %oi = arith.muli %oo, %c128 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<4096xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<8192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_reduce_1(%w: memref<65028096xf32>, %bias: memref<32xf32>, %out: memref<32514048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c8 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<65028096xf32>
      %bv = memref.load %bias[%c] : memref<32xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<32514048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_3(%a: memref<32514048xf32>, %b: memref<4096xf32>, %c: memref<130056192xf32>, %bias: memref<128xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 32 : index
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
          %av = memref.load %a[%a_index] : memref<32514048xf32>
          %bv = memref.load %b[%b_index] : memref<4096xf32>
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
        %e_b = memref.load %bias[%column] : memref<128xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_0(%x: memref<32514048xf32>, %col: memref<292626432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c3 = arith.constant 3 : index
    %c126 = arith.constant 126 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c127 = arith.constant 127 : index
    %c125 = arith.constant 125 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c8 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c126 : index
      %r3 = arith.divui %r2, %c126 : index
      %oy = arith.remui %r3, %c126 : index
      %nb_raw = arith.divui %r3, %c126 : index
      %nb = arith.remui %nb_raw, %c64 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c127 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c125 : index
      %iy = arith.remui %sy, %c126 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c127 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c125 : index
      %ix = arith.remui %sx, %c126 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c126 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c126 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c32 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<32514048xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<292626432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_3(%w: memref<36864xf32>, %out: memref<36864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c9 = arith.constant 9 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c8 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c32 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<36864xf32>
      memref.store %wl, %out[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_4(%a: memref<292626432xf32>, %b: memref<36864xf32>, %c: memref<130056192xf32>, %bias: memref<128xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 288 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 288 : index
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
          %av = memref.load %a[%a_index] : memref<292626432xf32>
          %bv = memref.load %b[%b_index] : memref<36864xf32>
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
        %e_b = memref.load %bias[%column] : memref<128xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_0(%in_0: memref<130056192xf32>, %in_1: memref<130056192xf32>, %dst: memref<260112384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c32 = arith.constant 32 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %ch4 = arith.remui %g4, %c64 : index
      %pix = arith.divui %g4, %c64 : index
      %in_b_0 = arith.cmpi ult, %ch4, %c32 : index
      %lc4_0 = arith.remui %ch4, %c32 : index
      %pb_0 = arith.muli %pix, %c128 : index
      %lcb_0 = arith.muli %lc4_0, %c4 : index
      %base_0 = arith.addi %pb_0, %lcb_0 : index
      %addr_0 = arith.addi %base_0, %l4 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<130056192xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch4, %c32 : index
      %lt_1 = arith.cmpi ult, %ch4, %c64 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh4_1 = arith.addi %ch4, %c0 : index
      %lc4_1 = arith.remui %sh4_1, %c32 : index
      %pb_1 = arith.muli %pix, %c128 : index
      %lcb_1 = arith.muli %lc4_1, %c4 : index
      %base_1 = arith.addi %pb_1, %lcb_1 : index
      %addr_1 = arith.addi %base_1, %l4 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<130056192xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      memref.store %cur_1, %dst[%i] : memref<260112384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool(%x: memref<260112384xf32>, %out: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c63 = arith.constant 63 : index
    %c126 = arith.constant 126 : index
    %c2 = arith.constant 2 : index
    %c256 = arith.constant 256 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c64 : index
      %ox = arith.remui %pix, %c63 : index
      %r1 = arith.divui %pix, %c63 : index
      %oy = arith.remui %r1, %c63 : index
      %b = arith.divui %r1, %c63 : index
      %b_h = arith.muli %b, %c126 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c126 : index
      %cy_0 = arith.remui %py_0, %c126 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c126 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c126 : index
      %cx_0_0 = arith.remui %px_0_0, %c126 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c256 : index
      %pb_0_0 = arith.addi %pc_0_0, %cbase : index
      %addr_0_0 = arith.addi %pb_0_0, %l4 : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<260112384xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c126 : index
      %cx_0_1 = arith.remui %px_0_1, %c126 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c256 : index
      %pb_0_1 = arith.addi %pc_0_1, %cbase : index
      %addr_0_1 = arith.addi %pb_0_1, %l4 : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<260112384xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %inx_0_2 = arith.cmpi ult, %px_0_2, %c126 : index
      %cx_0_2 = arith.remui %px_0_2, %c126 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c256 : index
      %pb_0_2 = arith.addi %pc_0_2, %cbase : index
      %addr_0_2 = arith.addi %pb_0_2, %l4 : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<260112384xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c126 : index
      %cy_1 = arith.remui %py_1, %c126 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c126 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c126 : index
      %cx_1_0 = arith.remui %px_1_0, %c126 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c256 : index
      %pb_1_0 = arith.addi %pc_1_0, %cbase : index
      %addr_1_0 = arith.addi %pb_1_0, %l4 : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<260112384xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c126 : index
      %cx_1_1 = arith.remui %px_1_1, %c126 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c256 : index
      %pb_1_1 = arith.addi %pc_1_1, %cbase : index
      %addr_1_1 = arith.addi %pb_1_1, %l4 : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<260112384xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %inx_1_2 = arith.cmpi ult, %px_1_2, %c126 : index
      %cx_1_2 = arith.remui %px_1_2, %c126 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c256 : index
      %pb_1_2 = arith.addi %pc_1_2, %cbase : index
      %addr_1_2 = arith.addi %pb_1_2, %l4 : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<260112384xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %iny_2 = arith.cmpi ult, %py_2, %c126 : index
      %cy_2 = arith.remui %py_2, %c126 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c126 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %inx_2_0 = arith.cmpi ult, %px_2_0, %c126 : index
      %cx_2_0 = arith.remui %px_2_0, %c126 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c256 : index
      %pb_2_0 = arith.addi %pc_2_0, %cbase : index
      %addr_2_0 = arith.addi %pb_2_0, %l4 : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<260112384xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %inx_2_1 = arith.cmpi ult, %px_2_1, %c126 : index
      %cx_2_1 = arith.remui %px_2_1, %c126 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c256 : index
      %pb_2_1 = arith.addi %pc_2_1, %cbase : index
      %addr_2_1 = arith.addi %pb_2_1, %l4 : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<260112384xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %inx_2_2 = arith.cmpi ult, %px_2_2, %c126 : index
      %cx_2_2 = arith.remui %px_2_2, %c126 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c256 : index
      %pb_2_2 = arith.addi %pc_2_2, %cbase : index
      %addr_2_2 = arith.addi %pb_2_2, %l4 : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<260112384xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_4(%w: memref<8192xf32>, %out: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c64 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c32 : index
      %oo = arith.remui %o, %c32 : index
      %oi = arith.muli %oo, %c256 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<8192xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_5(%a: memref<65028096xf32>, %b: memref<16384xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<65028096xf32>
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
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<16257024xf32>, %bias: memref<32xf32>, %out: memref<8128512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c8 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<16257024xf32>
      %bv = memref.load %bias[%c] : memref<32xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<8128512xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_6(%a: memref<8128512xf32>, %b: memref<4096xf32>, %c: memref<32514048xf32>, %bias: memref<128xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 32 : index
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
          %av = memref.load %a[%a_index] : memref<8128512xf32>
          %bv = memref.load %b[%b_index] : memref<4096xf32>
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
        %e_b = memref.load %bias[%column] : memref<128xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_1(%x: memref<8128512xf32>, %col: memref<73156608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c3 = arith.constant 3 : index
    %c63 = arith.constant 63 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c62 = arith.constant 62 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c8 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c8 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c63 : index
      %r3 = arith.divui %r2, %c63 : index
      %oy = arith.remui %r3, %c63 : index
      %nb_raw = arith.divui %r3, %c63 : index
      %nb = arith.remui %nb_raw, %c64 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c64 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c62 : index
      %iy = arith.remui %sy, %c63 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c64 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c62 : index
      %ix = arith.remui %sx, %c63 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c63 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c63 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c32 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<8128512xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<73156608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_7(%a: memref<73156608xf32>, %b: memref<36864xf32>, %c: memref<32514048xf32>, %bias: memref<128xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 288 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 288 : index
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
          %av = memref.load %a[%a_index] : memref<73156608xf32>
          %bv = memref.load %b[%b_index] : memref<36864xf32>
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
        %e_b = memref.load %bias[%column] : memref<128xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_1(%in_0: memref<32514048xf32>, %in_1: memref<32514048xf32>, %dst: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c32 = arith.constant 32 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %ch4 = arith.remui %g4, %c64 : index
      %pix = arith.divui %g4, %c64 : index
      %in_b_0 = arith.cmpi ult, %ch4, %c32 : index
      %lc4_0 = arith.remui %ch4, %c32 : index
      %pb_0 = arith.muli %pix, %c128 : index
      %lcb_0 = arith.muli %lc4_0, %c4 : index
      %base_0 = arith.addi %pb_0, %lcb_0 : index
      %addr_0 = arith.addi %base_0, %l4 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<32514048xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch4, %c32 : index
      %lt_1 = arith.cmpi ult, %ch4, %c64 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh4_1 = arith.addi %ch4, %c0 : index
      %lc4_1 = arith.remui %sh4_1, %c32 : index
      %pb_1 = arith.muli %pix, %c128 : index
      %lcb_1 = arith.muli %lc4_1, %c4 : index
      %base_1 = arith.addi %pb_1, %lcb_1 : index
      %addr_1 = arith.addi %base_1, %l4 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<32514048xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      memref.store %cur_1, %dst[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_5(%w: memref<12288xf32>, %out: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c48 = arith.constant 48 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c64 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c64 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c48 : index
      %oo = arith.remui %o, %c48 : index
      %oi = arith.muli %oo, %c256 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<12288xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_reduce_3(%w: memref<16257024xf32>, %bias: memref<48xf32>, %out: memref<12192768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c12 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c12 : index
      %pn = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<16257024xf32>
      %bv = memref.load %bias[%c] : memref<48xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<12192768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_8(%a: memref<12192768xf32>, %b: memref<9216xf32>, %c: memref<48771072xf32>, %bias: memref<192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 48 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 48 : index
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
          %av = memref.load %a[%a_index] : memref<12192768xf32>
          %bv = memref.load %b[%b_index] : memref<9216xf32>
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
        %e_b = memref.load %bias[%column] : memref<192xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<48771072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_2(%x: memref<12192768xf32>, %col: memref<109734912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c3 = arith.constant 3 : index
    %c63 = arith.constant 63 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c62 = arith.constant 62 : index
    %c48 = arith.constant 48 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c12 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c12 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c63 : index
      %r3 = arith.divui %r2, %c63 : index
      %oy = arith.remui %r3, %c63 : index
      %nb_raw = arith.divui %r3, %c63 : index
      %nb = arith.remui %nb_raw, %c64 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c64 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c62 : index
      %iy = arith.remui %sy, %c63 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c64 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c62 : index
      %ix = arith.remui %sx, %c63 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c63 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c63 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c48 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<12192768xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<109734912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_6(%w: memref<82944xf32>, %out: memref<82944xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c9 = arith.constant 9 : index
    %c48 = arith.constant 48 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c12 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c12 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c48 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<82944xf32>
      memref.store %wl, %out[%i] : memref<82944xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_9(%a: memref<109734912xf32>, %b: memref<82944xf32>, %c: memref<48771072xf32>, %bias: memref<192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 432 : index
    %n = arith.constant 192 : index
    %pb = arith.constant 432 : index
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
          %av = memref.load %a[%a_index] : memref<109734912xf32>
          %bv = memref.load %b[%b_index] : memref<82944xf32>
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
        %e_b = memref.load %bias[%column] : memref<192xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<48771072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_2(%in_0: memref<48771072xf32>, %in_1: memref<48771072xf32>, %dst: memref<97542144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c48 = arith.constant 48 : index
    %c192 = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %ch4 = arith.remui %g4, %c96 : index
      %pix = arith.divui %g4, %c96 : index
      %in_b_0 = arith.cmpi ult, %ch4, %c48 : index
      %lc4_0 = arith.remui %ch4, %c48 : index
      %pb_0 = arith.muli %pix, %c192 : index
      %lcb_0 = arith.muli %lc4_0, %c4 : index
      %base_0 = arith.addi %pb_0, %lcb_0 : index
      %addr_0 = arith.addi %base_0, %l4 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<48771072xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch4, %c48 : index
      %lt_1 = arith.cmpi ult, %ch4, %c96 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh4_1 = arith.addi %ch4, %c0 : index
      %lc4_1 = arith.remui %sh4_1, %c48 : index
      %pb_1 = arith.muli %pix, %c192 : index
      %lcb_1 = arith.muli %lc4_1, %c4 : index
      %base_1 = arith.addi %pb_1, %lcb_1 : index
      %addr_1 = arith.addi %base_1, %l4 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<48771072xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      memref.store %cur_1, %dst[%i] : memref<97542144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_7(%w: memref<18432xf32>, %out: memref<24576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %c48 = arith.constant 48 : index
    %c384 = arith.constant 384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c96 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c96 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c48 : index
      %oo = arith.remui %o, %c48 : index
      %oi = arith.muli %oo, %c384 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<18432xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<24576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_10(%a: memref<97542144xf32>, %b: memref<24576xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 384 : index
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
          %av = memref.load %a[%a_index] : memref<97542144xf32>
          %bv = memref.load %b[%b_index] : memref<24576xf32>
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
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_4(%w: memref<16257024xf32>, %bias: memref<64xf32>, %out: memref<16257024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c16 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %v0 = memref.load %w[%i] : memref<16257024xf32>
      %bv = memref.load %bias[%c] : memref<64xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_11(%a: memref<16257024xf32>, %b: memref<16384xf32>, %c: memref<65028096xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<16257024xf32>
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
        memref.store %e_r0, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_im2col_3(%x: memref<16257024xf32>, %col: memref<146313216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %c3 = arith.constant 3 : index
    %c63 = arith.constant 63 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c62 = arith.constant 62 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c16 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c16 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c63 : index
      %r3 = arith.divui %r2, %c63 : index
      %oy = arith.remui %r3, %c63 : index
      %nb_raw = arith.divui %r3, %c63 : index
      %nb = arith.remui %nb_raw, %c64 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c64 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c62 : index
      %iy = arith.remui %sy, %c63 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c64 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c62 : index
      %ix = arith.remui %sx, %c63 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c63 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c63 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<16257024xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<146313216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_8(%w: memref<147456xf32>, %out: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %c9 = arith.constant 9 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c16 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c16 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c64 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<147456xf32>
      memref.store %wl, %out[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_12(%a: memref<146313216xf32>, %b: memref<147456xf32>, %c: memref<65028096xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<146313216xf32>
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
        %e_b = memref.load %bias[%column] : memref<256xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_cat_3(%in_0: memref<65028096xf32>, %in_1: memref<65028096xf32>, %dst: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c64 = arith.constant 64 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %ch4 = arith.remui %g4, %c128 : index
      %pix = arith.divui %g4, %c128 : index
      %in_b_0 = arith.cmpi ult, %ch4, %c64 : index
      %lc4_0 = arith.remui %ch4, %c64 : index
      %pb_0 = arith.muli %pix, %c256 : index
      %lcb_0 = arith.muli %lc4_0, %c4 : index
      %base_0 = arith.addi %pb_0, %lcb_0 : index
      %addr_0 = arith.addi %base_0, %l4 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<65028096xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch4, %c64 : index
      %lt_1 = arith.cmpi ult, %ch4, %c128 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh4_1 = arith.addi %ch4, %c0 : index
      %lc4_1 = arith.remui %sh4_1, %c64 : index
      %pb_1 = arith.muli %pix, %c256 : index
      %lcb_1 = arith.muli %lc4_1, %c4 : index
      %base_1 = arith.addi %pb_1, %lcb_1 : index
      %addr_1 = arith.addi %base_1, %l4 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<65028096xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      memref.store %cur_1, %dst[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_0(%x: memref<130056192xf32>, %out: memref<31490048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c31 = arith.constant 31 : index
    %c63 = arith.constant 63 : index
    %c2 = arith.constant 2 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c128 : index
      %ox = arith.remui %pix, %c31 : index
      %r1 = arith.divui %pix, %c31 : index
      %oy = arith.remui %r1, %c31 : index
      %b = arith.divui %r1, %c31 : index
      %b_h = arith.muli %b, %c63 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c63 : index
      %cy_0 = arith.remui %py_0, %c63 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c63 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c63 : index
      %cx_0_0 = arith.remui %px_0_0, %c63 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c512 : index
      %pb_0_0 = arith.addi %pc_0_0, %cbase : index
      %addr_0_0 = arith.addi %pb_0_0, %l4 : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<130056192xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c63 : index
      %cx_0_1 = arith.remui %px_0_1, %c63 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c512 : index
      %pb_0_1 = arith.addi %pc_0_1, %cbase : index
      %addr_0_1 = arith.addi %pb_0_1, %l4 : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<130056192xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %inx_0_2 = arith.cmpi ult, %px_0_2, %c63 : index
      %cx_0_2 = arith.remui %px_0_2, %c63 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c512 : index
      %pb_0_2 = arith.addi %pc_0_2, %cbase : index
      %addr_0_2 = arith.addi %pb_0_2, %l4 : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<130056192xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c63 : index
      %cy_1 = arith.remui %py_1, %c63 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c63 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c63 : index
      %cx_1_0 = arith.remui %px_1_0, %c63 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c512 : index
      %pb_1_0 = arith.addi %pc_1_0, %cbase : index
      %addr_1_0 = arith.addi %pb_1_0, %l4 : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<130056192xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c63 : index
      %cx_1_1 = arith.remui %px_1_1, %c63 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c512 : index
      %pb_1_1 = arith.addi %pc_1_1, %cbase : index
      %addr_1_1 = arith.addi %pb_1_1, %l4 : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<130056192xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %inx_1_2 = arith.cmpi ult, %px_1_2, %c63 : index
      %cx_1_2 = arith.remui %px_1_2, %c63 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c512 : index
      %pb_1_2 = arith.addi %pc_1_2, %cbase : index
      %addr_1_2 = arith.addi %pb_1_2, %l4 : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<130056192xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %iny_2 = arith.cmpi ult, %py_2, %c63 : index
      %cy_2 = arith.remui %py_2, %c63 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c63 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %inx_2_0 = arith.cmpi ult, %px_2_0, %c63 : index
      %cx_2_0 = arith.remui %px_2_0, %c63 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c512 : index
      %pb_2_0 = arith.addi %pc_2_0, %cbase : index
      %addr_2_0 = arith.addi %pb_2_0, %l4 : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<130056192xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %inx_2_1 = arith.cmpi ult, %px_2_1, %c63 : index
      %cx_2_1 = arith.remui %px_2_1, %c63 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c512 : index
      %pb_2_1 = arith.addi %pc_2_1, %cbase : index
      %addr_2_1 = arith.addi %pb_2_1, %l4 : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<130056192xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %inx_2_2 = arith.cmpi ult, %px_2_2, %c63 : index
      %cx_2_2 = arith.remui %px_2_2, %c63 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c512 : index
      %pb_2_2 = arith.addi %pc_2_2, %cbase : index
      %addr_2_2 = arith.addi %pb_2_2, %l4 : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<130056192xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<31490048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_13(%a: memref<31490048xf32>, %b: memref<32768xf32>, %c: memref<3936256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<31490048xf32>
          %bv = memref.load %b[%b_index] : memref<32768xf32>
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
        memref.store %dot, %c[%c_index] : memref<3936256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_5(%w: memref<3936256xf32>, %bias: memref<64xf32>, %out: memref<3936256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c16 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %v0 = memref.load %w[%i] : memref<3936256xf32>
      %bv = memref.load %bias[%c] : memref<64xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<3936256xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_14(%a: memref<3936256xf32>, %b: memref<16384xf32>, %c: memref<15745024xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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

  func.func @nhwc_im2col_4(%x: memref<3936256xf32>, %col: memref<35426304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %c3 = arith.constant 3 : index
    %c31 = arith.constant 31 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c30 = arith.constant 30 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c16 : index
      %cbase = arith.muli %cp, %c4 : index
      %r0 = arith.divui %g4, %c16 : index
      %kw_i = arith.remui %r0, %c3 : index
      %r1 = arith.divui %r0, %c3 : index
      %kh_i = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %ox = arith.remui %r2, %c31 : index
      %r3 = arith.divui %r2, %c31 : index
      %oy = arith.remui %r3, %c31 : index
      %nb_raw = arith.divui %r3, %c31 : index
      %nb = arith.remui %nb_raw, %c64 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c1 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c32 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c30 : index
      %iy = arith.remui %sy, %c31 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c32 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c30 : index
      %ix = arith.remui %sx, %c31 : index
      %in_b = arith.andi %iny, %inx : i1
      %bh = arith.muli %nb, %c31 : index
      %bhi = arith.addi %bh, %iy : index
      %bhw = arith.muli %bhi, %c31 : index
      %pix = arith.addi %bhw, %ix : index
      %pc = arith.muli %pix, %c64 : index
      %pbase = arith.addi %pc, %cbase : index
      %addr = arith.addi %pbase, %l4 : index
      %ld = memref.load %x[%addr] : memref<3936256xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<35426304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_15(%a: memref<35426304xf32>, %b: memref<147456xf32>, %c: memref<15745024xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<35426304xf32>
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

  func.func @nhwc_cat_4(%in_0: memref<15745024xf32>, %in_1: memref<15745024xf32>, %dst: memref<31490048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c0 = arith.constant 0 : index
    %c64 = arith.constant 64 : index
    %c256 = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %ch4 = arith.remui %g4, %c128 : index
      %pix = arith.divui %g4, %c128 : index
      %in_b_0 = arith.cmpi ult, %ch4, %c64 : index
      %lc4_0 = arith.remui %ch4, %c64 : index
      %pb_0 = arith.muli %pix, %c256 : index
      %lcb_0 = arith.muli %lc4_0, %c4 : index
      %base_0 = arith.addi %pb_0, %lcb_0 : index
      %addr_0 = arith.addi %base_0, %l4 : index
      %v_0 = memref.load %in_0[%addr_0] : memref<15745024xf32>
      %cur_0 = arith.select %in_b_0, %v_0, %f00000000 : f32
      %ge_1 = arith.cmpi uge, %ch4, %c64 : index
      %lt_1 = arith.cmpi ult, %ch4, %c128 : index
      %in_b_1 = arith.andi %ge_1, %lt_1 : i1
      %sh4_1 = arith.addi %ch4, %c0 : index
      %lc4_1 = arith.remui %sh4_1, %c64 : index
      %pb_1 = arith.muli %pix, %c256 : index
      %lcb_1 = arith.muli %lc4_1, %c4 : index
      %base_1 = arith.addi %pb_1, %lcb_1 : index
      %addr_1 = arith.addi %base_1, %l4 : index
      %v_1 = memref.load %in_1[%addr_1] : memref<15745024xf32>
      %cur_1 = arith.select %in_b_1, %v_1, %cur_0 : f32
      memref.store %cur_1, %dst[%i] : memref<31490048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_16(%a: memref<31490048xf32>, %b: memref<512000xf32>, %c: memref<61504000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<31490048xf32>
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
        %e_b = memref.load %bias[%column] : memref<1000xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<61504000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<61504000xf32>, %dst: memref<61504000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 961 : index
    %channels = arith.constant 1000 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<61504000xf32>
      memref.store %v, %dst[%i] : memref<61504000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<61504000xf32>, %output: memref<64000xf32>, %count: index) {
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
