module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s52: memref<50331648xf32>, %s0: memref<14112xf32>, %s1: memref<96xf32>, %s2: memref<1536xf32>, %s3: memref<16xf32>, %s4: memref<1024xf32>, %s5: memref<64xf32>, %s6: memref<9216xf32>, %s7: memref<64xf32>, %s8: memref<2048xf32>, %s9: memref<16xf32>, %s10: memref<1024xf32>, %s11: memref<64xf32>, %s12: memref<9216xf32>, %s13: memref<64xf32>, %s14: memref<4096xf32>, %s15: memref<32xf32>, %s16: memref<4096xf32>, %s17: memref<128xf32>, %s18: memref<36864xf32>, %s19: memref<128xf32>, %s20: memref<8192xf32>, %s21: memref<32xf32>, %s22: memref<4096xf32>, %s23: memref<128xf32>, %s24: memref<36864xf32>, %s25: memref<128xf32>, %s26: memref<12288xf32>, %s27: memref<48xf32>, %s28: memref<9216xf32>, %s29: memref<192xf32>, %s30: memref<82944xf32>, %s31: memref<192xf32>, %s32: memref<18432xf32>, %s33: memref<48xf32>, %s34: memref<9216xf32>, %s35: memref<192xf32>, %s36: memref<82944xf32>, %s37: memref<192xf32>, %s38: memref<24576xf32>, %s39: memref<64xf32>, %s40: memref<16384xf32>, %s41: memref<256xf32>, %s42: memref<147456xf32>, %s43: memref<256xf32>, %s44: memref<32768xf32>, %s45: memref<64xf32>, %s46: memref<16384xf32>, %s47: memref<256xf32>, %s48: memref<147456xf32>, %s49: memref<256xf32>, %s50: memref<512000xf32>, %s51: memref<1000xf32>, %s93: memref<64000xf32>) {
    %c655452160 = arith.constant 655452160 : index
    %c20480 = arith.constant 20480 : index
    %c8192 = arith.constant 8192 : index
    %c393271296 = arith.constant 393271296 : index
    %c97542144 = arith.constant 97542144 : index
    %c3072 = arith.constant 3072 : index
    %c2048 = arith.constant 2048 : index
    %c16257024 = arith.constant 16257024 : index
    %c4096 = arith.constant 4096 : index
    %c65028096 = arith.constant 65028096 : index
    %c130056192 = arith.constant 130056192 : index
    %c260112384 = arith.constant 260112384 : index
    %c16384 = arith.constant 16384 : index
    %c12192768 = arith.constant 12192768 : index
    %c12288 = arith.constant 12288 : index
    %c48771072 = arith.constant 48771072 : index
    %c110592 = arith.constant 110592 : index
    %c24576 = arith.constant 24576 : index
    %c31490048 = arith.constant 31490048 : index
    %c15745024 = arith.constant 15745024 : index
    %c524288 = arith.constant 524288 : index
    %c65536 = arith.constant 65536 : index
    %c61504000 = arith.constant 61504000 : index
    %c64 = arith.constant 64 : index
    %ws_stem_im2col_655452160_s0 = memref.alloc() : memref<655452160xf32>
    %ws_stem_wpad_20480_s0 = memref.alloc() : memref<20480xf32>
    %ws_stem_prebias_524361728_s0 = memref.alloc() : memref<524361728xf32>
    %s53 = memref.alloc() : memref<393271296xf32>
    %s54 = memref.alloc() : memref<97542144xf32>
    %ws_conv_nhwc_krsc_3072_s3 = memref.alloc() : memref<3072xf32>
    %ws_conv_nhwc_prebias_32514048_s3 = memref.alloc() : memref<32514048xf32>
    %s56 = memref.alloc() : memref<16257024xf32>
    %ws_conv_nhwc_prebias_65028096_s5 = memref.alloc() : memref<65028096xf32>
    %s57 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_krsc_9216_s7 = memref.alloc() : memref<9216xf32>
    %ws_conv_nhwc_prebias_65028096_s7 = memref.alloc() : memref<65028096xf32>
    %s58 = memref.alloc() : memref<65028096xf32>
    %s59 = memref.alloc() : memref<130056192xf32>
    %ws_conv_nhwc_krsc_4096_s10 = memref.alloc() : memref<4096xf32>
    %ws_conv_nhwc_prebias_32514048_s10 = memref.alloc() : memref<32514048xf32>
    %s60 = memref.alloc() : memref<16257024xf32>
    %ws_conv_nhwc_prebias_65028096_s12 = memref.alloc() : memref<65028096xf32>
    %s61 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_krsc_9216_s14 = memref.alloc() : memref<9216xf32>
    %ws_conv_nhwc_prebias_65028096_s14 = memref.alloc() : memref<65028096xf32>
    %s62 = memref.alloc() : memref<65028096xf32>
    %s63 = memref.alloc() : memref<130056192xf32>
    %s64 = memref.alloc() : memref<32514048xf32>
    %s65 = memref.alloc() : memref<130056192xf32>
    %ws_conv_nhwc_krsc_36864_s21 = memref.alloc() : memref<36864xf32>
    %s66 = memref.alloc() : memref<130056192xf32>
    %s67 = memref.alloc() : memref<260112384xf32>
    %s68 = memref.alloc() : memref<65028096xf32>
    %s70 = memref.alloc() : memref<8128512xf32>
    %s71 = memref.alloc() : memref<32514048xf32>
    %ws_conv_nhwc_krsc_36864_s29 = memref.alloc() : memref<36864xf32>
    %s72 = memref.alloc() : memref<32514048xf32>
    %s73 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_krsc_16384_s32 = memref.alloc() : memref<16384xf32>
    %ws_conv_nhwc_prebias_16257024_s32 = memref.alloc() : memref<16257024xf32>
    %s74 = memref.alloc() : memref<12192768xf32>
    %ws_conv_nhwc_krsc_12288_s34 = memref.alloc() : memref<12288xf32>
    %ws_conv_nhwc_prebias_65028096_s34 = memref.alloc() : memref<65028096xf32>
    %s75 = memref.alloc() : memref<48771072xf32>
    %ws_conv_nhwc_krsc_110592_s36 = memref.alloc() : memref<110592xf32>
    %ws_conv_nhwc_prebias_65028096_s36 = memref.alloc() : memref<65028096xf32>
    %s76 = memref.alloc() : memref<48771072xf32>
    %s77 = memref.alloc() : memref<97542144xf32>
    %ws_conv_nhwc_krsc_24576_s39 = memref.alloc() : memref<24576xf32>
    %ws_conv_nhwc_prebias_16257024_s39 = memref.alloc() : memref<16257024xf32>
    %s78 = memref.alloc() : memref<12192768xf32>
    %ws_conv_nhwc_krsc_12288_s41 = memref.alloc() : memref<12288xf32>
    %ws_conv_nhwc_prebias_65028096_s41 = memref.alloc() : memref<65028096xf32>
    %s79 = memref.alloc() : memref<48771072xf32>
    %ws_conv_nhwc_krsc_110592_s43 = memref.alloc() : memref<110592xf32>
    %ws_conv_nhwc_prebias_65028096_s43 = memref.alloc() : memref<65028096xf32>
    %s80 = memref.alloc() : memref<48771072xf32>
    %s81 = memref.alloc() : memref<97542144xf32>
    %s82 = memref.alloc() : memref<16257024xf32>
    %ws_conv_nhwc_prebias_65028096_s48 = memref.alloc() : memref<65028096xf32>
    %s83 = memref.alloc() : memref<65028096xf32>
    %ws_conv_nhwc_krsc_147456_s50 = memref.alloc() : memref<147456xf32>
    %ws_conv_nhwc_prebias_65028096_s50 = memref.alloc() : memref<65028096xf32>
    %s84 = memref.alloc() : memref<65028096xf32>
    %s85 = memref.alloc() : memref<130056192xf32>
    %s86 = memref.alloc() : memref<31490048xf32>
    %s88 = memref.alloc() : memref<3936256xf32>
    %ws_conv_nhwc_prebias_15745024_s56 = memref.alloc() : memref<15745024xf32>
    %s89 = memref.alloc() : memref<15745024xf32>
    %ws_conv_nhwc_krsc_147456_s58 = memref.alloc() : memref<147456xf32>
    %ws_conv_nhwc_prebias_15745024_s58 = memref.alloc() : memref<15745024xf32>
    %s90 = memref.alloc() : memref<15745024xf32>
    %s91 = memref.alloc() : memref<31490048xf32>
    %ws_conv_nhwc_krsc_524288_s61 = memref.alloc() : memref<524288xf32>
    %ws_conv_nhwc_prebias_62980096_s61 = memref.alloc() : memref<62980096xf32>
    %s92 = memref.alloc() : memref<61504000xf32>
    %ws_nchw_s92_v1 = memref.alloc() : memref<61504000xf32>
    func.call @nchw_im2col_pad32(%s52, %ws_stem_im2col_655452160_s0, %c655452160) {kcert.stage = "s0_nhwc_stem_conv_wgmma_0"} : (memref<50331648xf32>, memref<655452160xf32>, index) -> ()
    func.call @weight_pad32(%s0, %ws_stem_wpad_20480_s0, %c20480) {kcert.stage = "s0_nhwc_stem_conv_wgmma_1"} : (memref<14112xf32>, memref<20480xf32>, index) -> ()
    func.call @conv2d(%ws_stem_im2col_655452160_s0, %ws_stem_wpad_20480_s0, %ws_stem_prebias_524361728_s0, %c8192) {kcert.stage = "s0_nhwc_stem_conv_wgmma_2"} : (memref<655452160xf32>, memref<20480xf32>, memref<524361728xf32>, index) -> ()
    func.call @conv_nhwc_reduce(%ws_stem_prebias_524361728_s0, %s1, %s53, %c393271296) {kcert.stage = "s0_nhwc_stem_conv_wgmma_3"} : (memref<524361728xf32>, memref<96xf32>, memref<393271296xf32>, index) -> ()
    func.call @nhwc_max_pool(%s53, %s54, %c97542144) {kcert.stage = "s2_nhwc_max_pool"} : (memref<393271296xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_krsc(%s2, %ws_conv_nhwc_krsc_3072_s3, %c3072) {kcert.stage = "s3_nhwc_conv_wgmma_0"} : (memref<1536xf32>, memref<3072xf32>, index) -> ()
    func.call @conv2d_0(%s54, %ws_conv_nhwc_krsc_3072_s3, %ws_conv_nhwc_prebias_32514048_s3, %c2048) {kcert.stage = "s3_nhwc_conv_wgmma_1"} : (memref<97542144xf32>, memref<3072xf32>, memref<32514048xf32>, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_prebias_32514048_s3, %s3, %s56, %c16257024) {kcert.stage = "s3_nhwc_conv_wgmma_2"} : (memref<32514048xf32>, memref<16xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv2d_1(%s56, %s4, %ws_conv_nhwc_prebias_65028096_s5, %c4096) {kcert.stage = "s5_nhwc_conv_wgmma_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_65028096_s5, %s5, %s57, %c65028096) {kcert.stage = "s5_nhwc_conv_wgmma_1"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @to_krsc(%s6, %ws_conv_nhwc_krsc_9216_s7) {kcert.stage = "s7_nhwc_conv_wgmma_0"} : (memref<9216xf32>, memref<9216xf32>) -> ()
    func.call @conv2d_2(%s56, %ws_conv_nhwc_krsc_9216_s7, %ws_conv_nhwc_prebias_65028096_s7, %c4096) {kcert.stage = "s7_nhwc_conv_wgmma_1"} : (memref<16257024xf32>, memref<9216xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_65028096_s7, %s7, %s58, %c65028096) {kcert.stage = "s7_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_cat(%s57, %s58, %s59, %c130056192) {kcert.stage = "s9_nhwc_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_krsc_0(%s8, %ws_conv_nhwc_krsc_4096_s10, %c4096) {kcert.stage = "s10_nhwc_conv_wgmma_0"} : (memref<2048xf32>, memref<4096xf32>, index) -> ()
    func.call @conv2d_3(%s59, %ws_conv_nhwc_krsc_4096_s10, %ws_conv_nhwc_prebias_32514048_s10, %c2048) {kcert.stage = "s10_nhwc_conv_wgmma_1"} : (memref<130056192xf32>, memref<4096xf32>, memref<32514048xf32>, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_prebias_32514048_s10, %s9, %s60, %c16257024) {kcert.stage = "s10_nhwc_conv_wgmma_2"} : (memref<32514048xf32>, memref<16xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv2d_1(%s60, %s10, %ws_conv_nhwc_prebias_65028096_s12, %c4096) {kcert.stage = "s12_nhwc_conv_wgmma_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_65028096_s12, %s11, %s61, %c65028096) {kcert.stage = "s12_nhwc_conv_wgmma_1"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @to_krsc(%s12, %ws_conv_nhwc_krsc_9216_s14) {kcert.stage = "s14_nhwc_conv_wgmma_0"} : (memref<9216xf32>, memref<9216xf32>) -> ()
    func.call @conv2d_2(%s60, %ws_conv_nhwc_krsc_9216_s14, %ws_conv_nhwc_prebias_65028096_s14, %c4096) {kcert.stage = "s14_nhwc_conv_wgmma_1"} : (memref<16257024xf32>, memref<9216xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_65028096_s14, %s13, %s62, %c65028096) {kcert.stage = "s14_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<64xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_cat(%s61, %s62, %s63, %c130056192) {kcert.stage = "s16_nhwc_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv2d_4(%s63, %s14, %s15, %s64, %c2048) {kcert.stage = "s17_nhwc_conv_wgmma"} : (memref<130056192xf32>, memref<4096xf32>, memref<32xf32>, memref<32514048xf32>, index) -> ()
    func.call @conv2d_5(%s64, %s16, %s17, %s65, %c8192) {kcert.stage = "s19_nhwc_conv_wgmma"} : (memref<32514048xf32>, memref<4096xf32>, memref<128xf32>, memref<130056192xf32>, index) -> ()
    func.call @to_krsc_0(%s18, %ws_conv_nhwc_krsc_36864_s21) {kcert.stage = "s21_nhwc_conv_wgmma_0"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_6(%s64, %ws_conv_nhwc_krsc_36864_s21, %s19, %s66, %c8192) {kcert.stage = "s21_nhwc_conv_wgmma_1"} : (memref<32514048xf32>, memref<36864xf32>, memref<128xf32>, memref<130056192xf32>, index) -> ()
    func.call @nhwc_cat_0(%s65, %s66, %s67, %c260112384) {kcert.stage = "s23_nhwc_cat"} : (memref<130056192xf32>, memref<130056192xf32>, memref<260112384xf32>, index) -> ()
    func.call @nhwc_max_pool_0(%s67, %s68, %c65028096) {kcert.stage = "s24_nhwc_max_pool"} : (memref<260112384xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv2d_7(%s68, %s20, %s21, %s70, %c2048) {kcert.stage = "s25_nhwc_conv_wgmma"} : (memref<65028096xf32>, memref<8192xf32>, memref<32xf32>, memref<8128512xf32>, index) -> ()
    func.call @conv2d_8(%s70, %s22, %s23, %s71, %c8192) {kcert.stage = "s27_nhwc_conv_wgmma"} : (memref<8128512xf32>, memref<4096xf32>, memref<128xf32>, memref<32514048xf32>, index) -> ()
    func.call @to_krsc_0(%s24, %ws_conv_nhwc_krsc_36864_s29) {kcert.stage = "s29_nhwc_conv_wgmma_0"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_9(%s70, %ws_conv_nhwc_krsc_36864_s29, %s25, %s72, %c8192) {kcert.stage = "s29_nhwc_conv_wgmma_1"} : (memref<8128512xf32>, memref<36864xf32>, memref<128xf32>, memref<32514048xf32>, index) -> ()
    func.call @nhwc_cat_1(%s71, %s72, %s73, %c65028096) {kcert.stage = "s31_nhwc_cat"} : (memref<32514048xf32>, memref<32514048xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_krsc_1(%s26, %ws_conv_nhwc_krsc_16384_s32, %c16384) {kcert.stage = "s32_nhwc_conv_wgmma_0"} : (memref<12288xf32>, memref<16384xf32>, index) -> ()
    func.call @conv2d_10(%s73, %ws_conv_nhwc_krsc_16384_s32, %ws_conv_nhwc_prebias_16257024_s32, %c4096) {kcert.stage = "s32_nhwc_conv_wgmma_1"} : (memref<65028096xf32>, memref<16384xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_prebias_16257024_s32, %s27, %s74, %c12192768) {kcert.stage = "s32_nhwc_conv_wgmma_2"} : (memref<16257024xf32>, memref<48xf32>, memref<12192768xf32>, index) -> ()
    func.call @conv_krsc_2(%s28, %ws_conv_nhwc_krsc_12288_s34, %c12288) {kcert.stage = "s34_nhwc_conv_wgmma_0"} : (memref<9216xf32>, memref<12288xf32>, index) -> ()
    func.call @conv2d_11(%s74, %ws_conv_nhwc_krsc_12288_s34, %ws_conv_nhwc_prebias_65028096_s34, %c16384) {kcert.stage = "s34_nhwc_conv_wgmma_1"} : (memref<12192768xf32>, memref<12288xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_prebias_65028096_s34, %s29, %s75, %c48771072) {kcert.stage = "s34_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<192xf32>, memref<48771072xf32>, index) -> ()
    func.call @conv_krsc_3(%s30, %ws_conv_nhwc_krsc_110592_s36, %c110592) {kcert.stage = "s36_nhwc_conv_wgmma_0"} : (memref<82944xf32>, memref<110592xf32>, index) -> ()
    func.call @conv2d_12(%s74, %ws_conv_nhwc_krsc_110592_s36, %ws_conv_nhwc_prebias_65028096_s36, %c16384) {kcert.stage = "s36_nhwc_conv_wgmma_1"} : (memref<12192768xf32>, memref<110592xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_prebias_65028096_s36, %s31, %s76, %c48771072) {kcert.stage = "s36_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<192xf32>, memref<48771072xf32>, index) -> ()
    func.call @nhwc_cat_2(%s75, %s76, %s77, %c97542144) {kcert.stage = "s38_nhwc_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_krsc_4(%s32, %ws_conv_nhwc_krsc_24576_s39, %c24576) {kcert.stage = "s39_nhwc_conv_wgmma_0"} : (memref<18432xf32>, memref<24576xf32>, index) -> ()
    func.call @conv2d_13(%s77, %ws_conv_nhwc_krsc_24576_s39, %ws_conv_nhwc_prebias_16257024_s39, %c4096) {kcert.stage = "s39_nhwc_conv_wgmma_1"} : (memref<97542144xf32>, memref<24576xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_prebias_16257024_s39, %s33, %s78, %c12192768) {kcert.stage = "s39_nhwc_conv_wgmma_2"} : (memref<16257024xf32>, memref<48xf32>, memref<12192768xf32>, index) -> ()
    func.call @conv_krsc_2(%s34, %ws_conv_nhwc_krsc_12288_s41, %c12288) {kcert.stage = "s41_nhwc_conv_wgmma_0"} : (memref<9216xf32>, memref<12288xf32>, index) -> ()
    func.call @conv2d_11(%s78, %ws_conv_nhwc_krsc_12288_s41, %ws_conv_nhwc_prebias_65028096_s41, %c16384) {kcert.stage = "s41_nhwc_conv_wgmma_1"} : (memref<12192768xf32>, memref<12288xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_prebias_65028096_s41, %s35, %s79, %c48771072) {kcert.stage = "s41_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<192xf32>, memref<48771072xf32>, index) -> ()
    func.call @conv_krsc_3(%s36, %ws_conv_nhwc_krsc_110592_s43, %c110592) {kcert.stage = "s43_nhwc_conv_wgmma_0"} : (memref<82944xf32>, memref<110592xf32>, index) -> ()
    func.call @conv2d_12(%s78, %ws_conv_nhwc_krsc_110592_s43, %ws_conv_nhwc_prebias_65028096_s43, %c16384) {kcert.stage = "s43_nhwc_conv_wgmma_1"} : (memref<12192768xf32>, memref<110592xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_prebias_65028096_s43, %s37, %s80, %c48771072) {kcert.stage = "s43_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<192xf32>, memref<48771072xf32>, index) -> ()
    func.call @nhwc_cat_2(%s79, %s80, %s81, %c97542144) {kcert.stage = "s45_nhwc_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv2d_14(%s81, %s38, %s39, %s82, %c4096) {kcert.stage = "s46_nhwc_conv_wgmma"} : (memref<97542144xf32>, memref<24576xf32>, memref<64xf32>, memref<16257024xf32>, index) -> ()
    func.call @conv2d_15(%s82, %s40, %ws_conv_nhwc_prebias_65028096_s48, %c16384) {kcert.stage = "s48_nhwc_conv_wgmma_0"} : (memref<16257024xf32>, memref<16384xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_bias_tail_0(%ws_conv_nhwc_prebias_65028096_s48, %s41, %s83, %c65028096) {kcert.stage = "s48_nhwc_conv_wgmma_1"} : (memref<65028096xf32>, memref<256xf32>, memref<65028096xf32>, index) -> ()
    func.call @to_krsc_1(%s42, %ws_conv_nhwc_krsc_147456_s50) {kcert.stage = "s50_nhwc_conv_wgmma_0"} : (memref<147456xf32>, memref<147456xf32>) -> ()
    func.call @conv2d_16(%s82, %ws_conv_nhwc_krsc_147456_s50, %ws_conv_nhwc_prebias_65028096_s50, %c16384) {kcert.stage = "s50_nhwc_conv_wgmma_1"} : (memref<16257024xf32>, memref<147456xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_bias_tail_0(%ws_conv_nhwc_prebias_65028096_s50, %s43, %s84, %c65028096) {kcert.stage = "s50_nhwc_conv_wgmma_2"} : (memref<65028096xf32>, memref<256xf32>, memref<65028096xf32>, index) -> ()
    func.call @nhwc_cat_3(%s83, %s84, %s85, %c130056192) {kcert.stage = "s52_nhwc_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @nhwc_max_pool_1(%s85, %s86, %c31490048) {kcert.stage = "s53_nhwc_max_pool"} : (memref<130056192xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv2d_17(%s86, %s44, %s45, %s88, %c4096) {kcert.stage = "s54_nhwc_conv_wgmma"} : (memref<31490048xf32>, memref<32768xf32>, memref<64xf32>, memref<3936256xf32>, index) -> ()
    func.call @conv2d_18(%s88, %s46, %ws_conv_nhwc_prebias_15745024_s56, %c16384) {kcert.stage = "s56_nhwc_conv_wgmma_0"} : (memref<3936256xf32>, memref<16384xf32>, memref<15745024xf32>, index) -> ()
    func.call @nhwc_bias_tail_1(%ws_conv_nhwc_prebias_15745024_s56, %s47, %s89, %c15745024) {kcert.stage = "s56_nhwc_conv_wgmma_1"} : (memref<15745024xf32>, memref<256xf32>, memref<15745024xf32>, index) -> ()
    func.call @to_krsc_1(%s48, %ws_conv_nhwc_krsc_147456_s58) {kcert.stage = "s58_nhwc_conv_wgmma_0"} : (memref<147456xf32>, memref<147456xf32>) -> ()
    func.call @conv2d_19(%s88, %ws_conv_nhwc_krsc_147456_s58, %ws_conv_nhwc_prebias_15745024_s58, %c16384) {kcert.stage = "s58_nhwc_conv_wgmma_1"} : (memref<3936256xf32>, memref<147456xf32>, memref<15745024xf32>, index) -> ()
    func.call @nhwc_bias_tail_1(%ws_conv_nhwc_prebias_15745024_s58, %s49, %s90, %c15745024) {kcert.stage = "s58_nhwc_conv_wgmma_2"} : (memref<15745024xf32>, memref<256xf32>, memref<15745024xf32>, index) -> ()
    func.call @nhwc_cat_4(%s89, %s90, %s91, %c31490048) {kcert.stage = "s60_nhwc_cat"} : (memref<15745024xf32>, memref<15745024xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv_krsc_5(%s50, %ws_conv_nhwc_krsc_524288_s61, %c524288) {kcert.stage = "s61_nhwc_conv_wgmma_0"} : (memref<512000xf32>, memref<524288xf32>, index) -> ()
    func.call @conv2d_20(%s91, %ws_conv_nhwc_krsc_524288_s61, %ws_conv_nhwc_prebias_62980096_s61, %c65536) {kcert.stage = "s61_nhwc_conv_wgmma_1"} : (memref<31490048xf32>, memref<524288xf32>, memref<62980096xf32>, index) -> ()
    func.call @conv_nhwc_reduce_3(%ws_conv_nhwc_prebias_62980096_s61, %s51, %s92, %c61504000) {kcert.stage = "s61_nhwc_conv_wgmma_2"} : (memref<62980096xf32>, memref<1000xf32>, memref<61504000xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s92, %ws_nchw_s92_v1, %c61504000) {kcert.stage = "s63_archived_pool_0"} : (memref<61504000xf32>, memref<61504000xf32>, index) -> ()
    func.call @pool(%ws_nchw_s92_v1, %s93, %c64) {kcert.stage = "s63_archived_pool_1"} : (memref<61504000xf32>, memref<64000xf32>, index) -> ()
    return
  }

  func.func @nchw_im2col_pad32(%x: memref<50331648xf32>, %col: memref<655452160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c147 = arith.constant 147 : index
    %c49 = arith.constant 49 : index
    %c7 = arith.constant 7 : index
    %c253 = arith.constant 253 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c512 = arith.constant 512 : index
    %c786432 = arith.constant 786432 : index
    %c262144 = arith.constant 262144 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c160 : index
      %pix = arith.divui %i, %c160 : index
      %k_ok = arith.cmpi ult, %k, %c147 : index
      %kc = arith.remui %k, %c147 : index
      %c_idx = arith.divui %kc, %c49 : index
      %rem_k = arith.remui %kc, %c49 : index
      %kh_i = arith.divui %rem_k, %c7 : index
      %kw_i = arith.remui %rem_k, %c7 : index
      %ox = arith.remui %pix, %c253 : index
      %r1 = arith.divui %pix, %c253 : index
      %oy = arith.remui %r1, %c253 : index
      %nb = arith.divui %r1, %c253 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c2 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c0 : index
      %hiy = arith.cmpi ult, %py, %c512 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c512 : index
      %iy = arith.remui %sy, %c512 : index
      %lox = arith.cmpi uge, %px, %c0 : index
      %hix = arith.cmpi ult, %px, %c512 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c512 : index
      %ix = arith.remui %sx, %c512 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %b_off = arith.muli %nb, %c786432 : index
      %c_off = arith.muli %c_idx, %c262144 : index
      %bc = arith.addi %b_off, %c_off : index
      %y_off = arith.muli %iy, %c512 : index
      %yx = arith.addi %y_off, %ix : index
      %addr = arith.addi %bc, %yx : index
      %ld = memref.load %x[%addr] : memref<50331648xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<655452160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @weight_pad32(%w: memref<14112xf32>, %wp: memref<20480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c147 = arith.constant 147 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c160 : index
      %o = arith.divui %i, %c160 : index
      %k_ok = arith.cmpi ult, %k, %c147 : index
      %kc = arith.remui %k, %c147 : index
      %o_ok = arith.cmpi ult, %o, %c96 : index
      %ok = arith.andi %k_ok, %o_ok : i1
      %oo = arith.remui %o, %c96 : index
      %ob = arith.muli %oo, %c147 : index
      %addr = arith.addi %ob, %kc : index
      %ld = memref.load %w[%addr] : memref<14112xf32>
      %v = arith.select %ok, %ld, %f00000000 : f32
      memref.store %v, %wp[%i] : memref<20480xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<655452160xf32>, %weight: memref<20480xf32>, %output: memref<524361728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 10241440 : index
    %batch_stride = arith.constant 10241440 : index
    %out_length = arith.constant 64009 : index
    %terms = arith.constant 160 : index
    %taps = arith.constant 160 : index
    %kernel_w = arith.constant 160 : index
    %out_w = arith.constant 253 : index
    %stride_h = arith.constant 40480 : index
    %step_w = arith.constant 160 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 524361728 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<655452160xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<20480xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<524361728xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<524361728xf32>, %bias: memref<96xf32>, %out: memref<393271296xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c24 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c24 : index
      %pn = arith.muli %pix, %c128 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<524361728xf32>
      %bv = memref.load %bias[%c] : memref<96xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<393271296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool(%x: memref<393271296xf32>, %out: memref<97542144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c24 = arith.constant 24 : index
    %c126 = arith.constant 126 : index
    %c253 = arith.constant 253 : index
    %c2 = arith.constant 2 : index
    %c96 = arith.constant 96 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c24 : index
      %cbase = arith.muli %cp, %c4 : index
      %pix = arith.divui %g4, %c24 : index
      %ox = arith.remui %pix, %c126 : index
      %r1 = arith.divui %pix, %c126 : index
      %oy = arith.remui %r1, %c126 : index
      %b = arith.divui %r1, %c126 : index
      %b_h = arith.muli %b, %c253 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c253 : index
      %cy_0 = arith.remui %py_0, %c253 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c253 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c253 : index
      %cx_0_0 = arith.remui %px_0_0, %c253 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c96 : index
      %pb_0_0 = arith.addi %pc_0_0, %cbase : index
      %addr_0_0 = arith.addi %pb_0_0, %l4 : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<393271296xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c253 : index
      %cx_0_1 = arith.remui %px_0_1, %c253 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c96 : index
      %pb_0_1 = arith.addi %pc_0_1, %cbase : index
      %addr_0_1 = arith.addi %pb_0_1, %l4 : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<393271296xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %inx_0_2 = arith.cmpi ult, %px_0_2, %c253 : index
      %cx_0_2 = arith.remui %px_0_2, %c253 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c96 : index
      %pb_0_2 = arith.addi %pc_0_2, %cbase : index
      %addr_0_2 = arith.addi %pb_0_2, %l4 : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<393271296xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c253 : index
      %cy_1 = arith.remui %py_1, %c253 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c253 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c253 : index
      %cx_1_0 = arith.remui %px_1_0, %c253 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c96 : index
      %pb_1_0 = arith.addi %pc_1_0, %cbase : index
      %addr_1_0 = arith.addi %pb_1_0, %l4 : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<393271296xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c253 : index
      %cx_1_1 = arith.remui %px_1_1, %c253 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c96 : index
      %pb_1_1 = arith.addi %pc_1_1, %cbase : index
      %addr_1_1 = arith.addi %pb_1_1, %l4 : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<393271296xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %inx_1_2 = arith.cmpi ult, %px_1_2, %c253 : index
      %cx_1_2 = arith.remui %px_1_2, %c253 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c96 : index
      %pb_1_2 = arith.addi %pc_1_2, %cbase : index
      %addr_1_2 = arith.addi %pb_1_2, %l4 : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<393271296xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %iny_2 = arith.cmpi ult, %py_2, %c253 : index
      %cy_2 = arith.remui %py_2, %c253 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c253 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %inx_2_0 = arith.cmpi ult, %px_2_0, %c253 : index
      %cx_2_0 = arith.remui %px_2_0, %c253 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c96 : index
      %pb_2_0 = arith.addi %pc_2_0, %cbase : index
      %addr_2_0 = arith.addi %pb_2_0, %l4 : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<393271296xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %inx_2_1 = arith.cmpi ult, %px_2_1, %c253 : index
      %cx_2_1 = arith.remui %px_2_1, %c253 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c96 : index
      %pb_2_1 = arith.addi %pc_2_1, %cbase : index
      %addr_2_1 = arith.addi %pb_2_1, %l4 : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<393271296xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %inx_2_2 = arith.cmpi ult, %px_2_2, %c253 : index
      %cx_2_2 = arith.remui %px_2_2, %c253 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c96 : index
      %pb_2_2 = arith.addi %pc_2_2, %cbase : index
      %addr_2_2 = arith.addi %pb_2_2, %l4 : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<393271296xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<97542144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc(%w: memref<1536xf32>, %out: memref<3072xf32>, %count: index) {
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
      memref.store %ws, %out[%i] : memref<3072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<97542144xf32>, %weight: memref<3072xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 1524096 : index
    %batch_stride = arith.constant 1524096 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 96 : index
    %taps = arith.constant 96 : index
    %kernel_w = arith.constant 96 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 12096 : index
    %step_w = arith.constant 96 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 32514048 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<97542144xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<3072xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<32514048xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<32514048xf32>, %bias: memref<16xf32>, %out: memref<16257024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c4 : index
      %pn = arith.muli %pix, %c32 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<32514048xf32>
      %bv = memref.load %bias[%c] : memref<16xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<16257024xf32>, %weight: memref<1024xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 254016 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 16 : index
    %taps = arith.constant 16 : index
    %kernel_w = arith.constant 16 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 2016 : index
    %step_w = arith.constant 16 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 65028096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16257024xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1024xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<65028096xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail(%src: memref<65028096xf32>, %bias: memref<64xf32>, %dst: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %cOC4 = arith.constant 16 : index
    %zf = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %cOC4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %x = memref.load %src[%i] : memref<65028096xf32>
      %b = memref.load %bias[%c] : memref<64xf32>
      %v0 = arith.addf %x, %b : f32
      %pos = arith.cmpf ogt, %v0, %zf : f32
      %v1 = arith.select %pos, %v0, %zf : f32
      memref.store %v1, %dst[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc(%weight: memref<9216xf32>, %krsc: memref<9216xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 9216 : index
    %channels = arith.constant 16 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<9216xf32>
      memref.store %w, %krsc[%i] : memref<9216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<16257024xf32>, %weight: memref<9216xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 254016 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 144 : index
    %taps = arith.constant 144 : index
    %kernel_w = arith.constant 48 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 2016 : index
    %step_w = arith.constant 16 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 126 : index
    %extent_h = arith.constant 126 : index
    %shift_h = arith.constant 125 : index
    %pad_w = arith.constant 16 : index
    %limit_w = arith.constant 2031 : index
    %extent_w = arith.constant 2016 : index
    %shift_w = arith.constant 2000 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 65028096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<65028096xf32>
          scf.yield
        } else {
          scf.yield
        }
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

  func.func @conv_krsc_0(%w: memref<2048xf32>, %out: memref<4096xf32>, %count: index) {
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
      memref.store %ws, %out[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<130056192xf32>, %weight: memref<4096xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 2032128 : index
    %batch_stride = arith.constant 2032128 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 16128 : index
    %step_w = arith.constant 128 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 32514048 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<32514048xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_4(%input: memref<130056192xf32>, %weight: memref<4096xf32>, %conv_bias: memref<32xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 2032128 : index
    %batch_stride = arith.constant 2032128 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 16128 : index
    %step_w = arith.constant 128 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 32514048 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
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
        %bv = memref.load %conv_bias[%channel] : memref<32xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<32514048xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_5(%input: memref<32514048xf32>, %weight: memref<4096xf32>, %conv_bias: memref<128xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 508032 : index
    %batch_stride = arith.constant 508032 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 32 : index
    %taps = arith.constant 32 : index
    %kernel_w = arith.constant 32 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 4032 : index
    %step_w = arith.constant 32 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 130056192 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<32514048xf32>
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
        %bv = memref.load %conv_bias[%channel] : memref<128xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<130056192xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc_0(%weight: memref<36864xf32>, %krsc: memref<36864xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 36864 : index
    %channels = arith.constant 32 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<36864xf32>
      memref.store %w, %krsc[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_6(%input: memref<32514048xf32>, %weight: memref<36864xf32>, %conv_bias: memref<128xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 508032 : index
    %batch_stride = arith.constant 508032 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 288 : index
    %taps = arith.constant 288 : index
    %kernel_w = arith.constant 96 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 4032 : index
    %step_w = arith.constant 32 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 126 : index
    %extent_h = arith.constant 126 : index
    %shift_h = arith.constant 125 : index
    %pad_w = arith.constant 32 : index
    %limit_w = arith.constant 4063 : index
    %extent_w = arith.constant 4032 : index
    %shift_w = arith.constant 4000 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 130056192 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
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
        %bv = memref.load %conv_bias[%channel] : memref<128xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<130056192xf32>
          scf.yield
        } else {
          scf.yield
        }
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

  func.func @nhwc_max_pool_0(%x: memref<260112384xf32>, %out: memref<65028096xf32>, %count: index) {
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

  func.func @conv2d_7(%input: memref<65028096xf32>, %weight: memref<8192xf32>, %conv_bias: memref<32xf32>, %output: memref<8128512xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 1016064 : index
    %batch_stride = arith.constant 1016064 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 256 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 16128 : index
    %step_w = arith.constant 256 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 32 : index
    %store_capacity = arith.constant 8128512 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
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
        %bv = memref.load %conv_bias[%channel] : memref<32xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<8128512xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_8(%input: memref<8128512xf32>, %weight: memref<4096xf32>, %conv_bias: memref<128xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 127008 : index
    %batch_stride = arith.constant 127008 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 32 : index
    %taps = arith.constant 32 : index
    %kernel_w = arith.constant 32 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 2016 : index
    %step_w = arith.constant 32 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 32514048 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<8128512xf32>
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
        %bv = memref.load %conv_bias[%channel] : memref<128xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<32514048xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_9(%input: memref<8128512xf32>, %weight: memref<36864xf32>, %conv_bias: memref<128xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 127008 : index
    %batch_stride = arith.constant 127008 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 288 : index
    %taps = arith.constant 288 : index
    %kernel_w = arith.constant 96 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 2016 : index
    %step_w = arith.constant 32 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 63 : index
    %shift_h = arith.constant 62 : index
    %pad_w = arith.constant 32 : index
    %limit_w = arith.constant 2047 : index
    %extent_w = arith.constant 2016 : index
    %shift_w = arith.constant 1984 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 32514048 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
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
        %bv = memref.load %conv_bias[%channel] : memref<128xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<32514048xf32>
          scf.yield
        } else {
          scf.yield
        }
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

  func.func @conv_krsc_1(%w: memref<12288xf32>, %out: memref<16384xf32>, %count: index) {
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

  func.func @conv2d_10(%input: memref<65028096xf32>, %weight: memref<16384xf32>, %output: memref<16257024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1016064 : index
    %batch_stride = arith.constant 1016064 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 256 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 16128 : index
    %step_w = arith.constant 256 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 16257024 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<65028096xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<16257024xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_1(%w: memref<16257024xf32>, %bias: memref<48xf32>, %out: memref<12192768xf32>, %count: index) {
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

  func.func @conv_krsc_2(%w: memref<9216xf32>, %out: memref<12288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c1 = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c48 = arith.constant 48 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c12 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c12 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c192 : index
      %oo = arith.remui %o, %c192 : index
      %oi = arith.muli %oo, %c48 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<9216xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<12288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_11(%input: memref<12192768xf32>, %weight: memref<12288xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 190512 : index
    %batch_stride = arith.constant 190512 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 48 : index
    %taps = arith.constant 48 : index
    %kernel_w = arith.constant 48 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 3024 : index
    %step_w = arith.constant 48 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 65028096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<12192768xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<65028096xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<65028096xf32>, %bias: memref<192xf32>, %out: memref<48771072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c48 = arith.constant 48 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c48 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c48 : index
      %pn = arith.muli %pix, %c256 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<65028096xf32>
      %bv = memref.load %bias[%c] : memref<192xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<48771072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_krsc_3(%w: memref<82944xf32>, %out: memref<110592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c9 = arith.constant 9 : index
    %c192 = arith.constant 192 : index
    %c48 = arith.constant 48 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c12 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c12 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %live = arith.cmpi ult, %o, %c192 : index
      %oo = arith.remui %o, %c192 : index
      %oi = arith.muli %oo, %c48 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<82944xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<110592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_12(%input: memref<12192768xf32>, %weight: memref<110592xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 190512 : index
    %batch_stride = arith.constant 190512 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 432 : index
    %taps = arith.constant 432 : index
    %kernel_w = arith.constant 144 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 3024 : index
    %step_w = arith.constant 48 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 63 : index
    %shift_h = arith.constant 62 : index
    %pad_w = arith.constant 48 : index
    %limit_w = arith.constant 3071 : index
    %extent_w = arith.constant 3024 : index
    %shift_w = arith.constant 2976 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 65028096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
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
          %w = memref.load %weight[%weight_index] : memref<110592xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<65028096xf32>
          scf.yield
        } else {
          scf.yield
        }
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

  func.func @conv_krsc_4(%w: memref<18432xf32>, %out: memref<24576xf32>, %count: index) {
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

  func.func @conv2d_13(%input: memref<97542144xf32>, %weight: memref<24576xf32>, %output: memref<16257024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1524096 : index
    %batch_stride = arith.constant 1524096 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 384 : index
    %taps = arith.constant 384 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 24192 : index
    %step_w = arith.constant 384 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 16257024 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<16257024xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_14(%input: memref<97542144xf32>, %weight: memref<24576xf32>, %conv_bias: memref<64xf32>, %output: memref<16257024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1524096 : index
    %batch_stride = arith.constant 1524096 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 384 : index
    %taps = arith.constant 384 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 24192 : index
    %step_w = arith.constant 384 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 16257024 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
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
        %bv = memref.load %conv_bias[%channel] : memref<64xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<16257024xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_15(%input: memref<16257024xf32>, %weight: memref<16384xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 254016 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 64 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 4032 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 65028096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16257024xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<65028096xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_0(%src: memref<65028096xf32>, %bias: memref<256xf32>, %dst: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %cOC4 = arith.constant 64 : index
    %zf = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %cOC4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %x = memref.load %src[%i] : memref<65028096xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      %pos = arith.cmpf ogt, %v0, %zf : f32
      %v1 = arith.select %pos, %v0, %zf : f32
      memref.store %v1, %dst[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_1(%weight: memref<147456xf32>, %krsc: memref<147456xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 147456 : index
    %channels = arith.constant 64 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<147456xf32>
      memref.store %w, %krsc[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_16(%input: memref<16257024xf32>, %weight: memref<147456xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 254016 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 4032 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 63 : index
    %shift_h = arith.constant 62 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 4095 : index
    %extent_w = arith.constant 4032 : index
    %shift_w = arith.constant 3968 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 65028096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<65028096xf32>
          scf.yield
        } else {
          scf.yield
        }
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

  func.func @nhwc_max_pool_1(%x: memref<130056192xf32>, %out: memref<31490048xf32>, %count: index) {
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

  func.func @conv2d_17(%input: memref<31490048xf32>, %weight: memref<32768xf32>, %conv_bias: memref<64xf32>, %output: memref<3936256xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 492032 : index
    %batch_stride = arith.constant 492032 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 512 : index
    %kernel_w = arith.constant 512 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 15872 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_zero = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 3936256 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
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
        %bv = memref.load %conv_bias[%channel] : memref<64xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep_pos = arith.cmpf ogt, %biased, %ep_zero : f32
        %ep_relu = arith.select %ep_pos, %biased, %ep_zero : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %ep_relu, %output[%store_address] : memref<3936256xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_18(%input: memref<3936256xf32>, %weight: memref<16384xf32>, %output: memref<15745024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 61504 : index
    %batch_stride = arith.constant 61504 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 64 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 1984 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 15745024 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<3936256xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<15745024xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_1(%src: memref<15745024xf32>, %bias: memref<256xf32>, %dst: memref<15745024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %cOC4 = arith.constant 64 : index
    %zf = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %cOC4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %x = memref.load %src[%i] : memref<15745024xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      %pos = arith.cmpf ogt, %v0, %zf : f32
      %v1 = arith.select %pos, %v0, %zf : f32
      memref.store %v1, %dst[%i] : memref<15745024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_19(%input: memref<3936256xf32>, %weight: memref<147456xf32>, %output: memref<15745024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 61504 : index
    %batch_stride = arith.constant 61504 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 1984 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 31 : index
    %extent_h = arith.constant 31 : index
    %shift_h = arith.constant 30 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 2047 : index
    %extent_w = arith.constant 1984 : index
    %shift_w = arith.constant 1920 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 15745024 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<15745024xf32>
          scf.yield
        } else {
          scf.yield
        }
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

  func.func @conv_krsc_5(%w: memref<512000xf32>, %out: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c1 = arith.constant 1 : index
    %c1000 = arith.constant 1000 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c128 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %r = arith.divui %g4, %c128 : index
      %tap = arith.remui %r, %c1 : index
      %o = arith.divui %r, %c1 : index
      %live = arith.cmpi ult, %o, %c1000 : index
      %oo = arith.remui %o, %c1000 : index
      %oi = arith.muli %oo, %c512 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c1 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<512000xf32>
      %ws = arith.select %live, %wl, %f00000000 : f32
      memref.store %ws, %out[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_20(%input: memref<31490048xf32>, %weight: memref<524288xf32>, %output: memref<62980096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 1024 : index
    %plane = arith.constant 492032 : index
    %batch_stride = arith.constant 492032 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 512 : index
    %taps = arith.constant 512 : index
    %kernel_w = arith.constant 512 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 15872 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 1024 : index
    %store_capacity = arith.constant 62980096 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<31490048xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<524288xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<62980096xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_3(%w: memref<62980096xf32>, %bias: memref<1000xf32>, %out: memref<61504000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c250 = arith.constant 250 : index
    %c1024 = arith.constant 1024 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %c250 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %pix = arith.divui %g4, %c250 : index
      %pn = arith.muli %pix, %c1024 : index
      %pbase = arith.addi %pn, %cbase : index
      %src = arith.addi %pbase, %l4 : index
      %v0 = memref.load %w[%src] : memref<62980096xf32>
      %bv = memref.load %bias[%c] : memref<1000xf32>
      %biased = arith.addf %v0, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<61504000xf32>
    } {kcert.id = "elem"}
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

  func.func @pool(%input: memref<61504000xf32>, %output: memref<64000xf32>, %count: index) {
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
