module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s16: memref<154140672xf32>, %s0: memref<34848xf32>, %s1: memref<96xf32>, %s2: memref<614400xf32>, %s3: memref<256xf32>, %s4: memref<884736xf32>, %s5: memref<384xf32>, %s6: memref<1327104xf32>, %s7: memref<384xf32>, %s8: memref<884736xf32>, %s9: memref<256xf32>, %s10: memref<37748736xf32>, %s11: memref<4096xf32>, %s12: memref<16777216xf32>, %s13: memref<4096xf32>, %s14: memref<4096000xf32>, %s30: memref<1024000xf32>, %s15: memref<1000xf32>) {
    %c159694848 = arith.constant 159694848 : index
    %c41472 = arith.constant 41472 : index
    %c98304 = arith.constant 98304 : index
    %c297369600 = arith.constant 297369600 : index
    %c32 = arith.constant 32 : index
    %c864 = arith.constant 864 : index
    %c3456 = arith.constant 3456 : index
    %c69632 = arith.constant 69632 : index
    %c1088 = arith.constant 1088 : index
    %c1280 = arith.constant 1280 : index
    %c2654208 = arith.constant 2654208 : index
    %c27 = arith.constant 27 : index
    %c1572864 = arith.constant 1572864 : index
    %c64 = arith.constant 64 : index
    %c54 = arith.constant 54 : index
    %c0 = arith.constant 0 : index
    %c94371840 = arith.constant 94371840 : index
    %c12582912 = arith.constant 12582912 : index
    %c24576 = arith.constant 24576 : index
    %c278528 = arith.constant 278528 : index
    %c1024 = arith.constant 1024 : index
    %c192 = arith.constant 192 : index
    %c262144 = arith.constant 262144 : index
    %c7077888 = arith.constant 7077888 : index
    %c34 = arith.constant 34 : index
    %c191102976 = arith.constant 191102976 : index
    %c12845056 = arith.constant 12845056 : index
    %c384 = arith.constant 384 : index
    %c50176 = arith.constant 50176 : index
    %c256 = arith.constant 256 : index
    %c66453504 = arith.constant 66453504 : index
    %c147456 = arith.constant 147456 : index
    %c19267584 = arith.constant 19267584 : index
    %c44302336 = arith.constant 44302336 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c4608 = arith.constant 4608 : index
    %c8192 = arith.constant 8192 : index
    %c1000 = arith.constant 1000 : index
    %c512 = arith.constant 512 : index
    %ws_conv_s2d_x_159694848_s0 = memref.alloc() : memref<159694848xf32>
    %ws_conv_s2d_w_41472_s0 = memref.alloc() : memref<41472xf32>
    %s17 = memref.alloc() : memref<297369600xf32>
    %s18 = memref.alloc() : memref<71663616xf32>
    %ws_conv_fft_tab_32_s3 = memref.alloc() : memref<32xf32>
    %ws_conv_fft_dw_864_s3 = memref.alloc() : memref<864xf32>
    %ws_conv_fft_g_3456_s3 = memref.alloc() : memref<3456xf32>
    %ws_conv_fft_hr_69632_s3 = memref.alloc() : memref<69632xf32>
    %ws_conv_fft_d_1088_s3 = memref.alloc() : memref<1088xf32>
    %ws_conv_fft_g2_1280_s3 = memref.alloc() : memref<1280xf32>
    %ws_conv_fft_t1_84934656_s3 = memref.alloc() : memref<84934656xf32>
    %ws_conv_fft_x1_100663296_s3 = memref.alloc() : memref<100663296xf32>
    %ws_conv_fft_xt_106954752_s3 = memref.alloc() : memref<106954752xf32>
    %ws_conv_fft_w1_4177920_s3 = memref.alloc() : memref<4177920xf32>
    %ws_conv_fft_wt_53477376_s3 = memref.alloc() : memref<53477376xf32>
    %ws_conv_fft_z_285212672_s3 = memref.alloc() : memref<285212672xf32>
    %ws_conv_fft_u_285212672_s3 = memref.alloc() : memref<285212672xf32>
    %ws_conv_fft_y1_226492416_s3 = memref.alloc() : memref<226492416xf32>
    %s20 = memref.alloc() : memref<191102976xf32>
    %s21 = memref.alloc() : memref<44302336xf32>
    %ws_conv_wgg_u_0_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_1_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_2_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_3_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_4_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_5_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_6_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_7_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_8_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_9_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_10_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_11_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_12_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_13_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_14_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_15_98304_s6 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_v_0_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_1_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_2_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_3_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_4_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_5_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_6_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_7_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_8_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_9_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_10_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_11_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_12_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_13_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_14_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_v_15_12845056_s6 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_0_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_1_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_2_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_3_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_4_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_5_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_6_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_7_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_8_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_9_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_10_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_11_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_12_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_13_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_14_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_15_19267584_s6 = memref.alloc() : memref<19267584xf32>
    %s23 = memref.alloc() : memref<66453504xf32>
    %ws_conv_wgg_u_0_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_1_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_2_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_3_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_4_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_5_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_6_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_7_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_8_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_9_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_10_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_11_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_12_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_13_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_14_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_u_15_147456_s8 = memref.alloc() : memref<147456xf32>
    %ws_conv_wgg_v_0_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_1_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_2_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_3_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_4_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_5_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_6_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_7_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_8_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_9_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_10_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_11_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_12_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_13_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_14_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_15_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_0_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_1_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_2_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_3_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_4_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_5_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_6_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_7_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_8_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_9_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_10_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_11_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_12_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_13_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_14_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_15_19267584_s8 = memref.alloc() : memref<19267584xf32>
    %s24 = memref.alloc() : memref<66453504xf32>
    %ws_conv_wgg_u_0_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_1_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_2_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_3_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_4_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_5_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_6_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_7_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_8_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_9_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_10_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_11_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_12_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_13_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_14_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_u_15_98304_s10 = memref.alloc() : memref<98304xf32>
    %ws_conv_wgg_v_0_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_1_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_2_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_3_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_4_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_5_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_6_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_7_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_8_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_9_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_10_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_11_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_12_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_13_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_14_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_v_15_19267584_s10 = memref.alloc() : memref<19267584xf32>
    %ws_conv_wgg_m_0_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_1_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_2_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_3_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_4_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_5_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_6_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_7_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_8_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_9_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_10_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_11_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_12_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_13_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_14_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_15_12845056_s10 = memref.alloc() : memref<12845056xf32>
    %s25 = memref.alloc() : memref<44302336xf32>
    %s26 = memref.alloc() : memref<9437184xf32>
    %ws_s28_8388608_s13 = memref.alloc() : memref<8388608xf32>
    %s28 = memref.alloc() : memref<4194304xf32>
    %ws_s29_8388608_s15 = memref.alloc() : memref<8388608xf32>
    %s29 = memref.alloc() : memref<4194304xf32>
    %ws_s30_8192000_s17 = memref.alloc() : memref<8192000xf32>
    %sv_ws_conv_fft_xt_106954752_s3_0 = memref.subview %ws_conv_fft_xt_106954752_s3[%c0][94371840][1] : memref<106954752xf32> to memref<94371840xf32, strided<[1], offset: ?>>
    %sv_ws_conv_fft_xt_106954752_s3_94371840 = memref.subview %ws_conv_fft_xt_106954752_s3[%c94371840][12582912][1] : memref<106954752xf32> to memref<12582912xf32, strided<[1], offset: ?>>
    func.call @conv_s2d_input(%s16, %ws_conv_s2d_x_159694848_s0, %c159694848) {kcert.stage = "s0_archived_conv_s2d_0"} : (memref<154140672xf32>, memref<159694848xf32>, index) -> ()
    func.call @conv_s2d_weight(%s0, %ws_conv_s2d_w_41472_s0, %c41472) {kcert.stage = "s0_archived_conv_s2d_1"} : (memref<34848xf32>, memref<41472xf32>, index) -> ()
    func.call @conv2d(%ws_conv_s2d_x_159694848_s0, %ws_conv_s2d_w_41472_s0, %s17, %c98304) {kcert.stage = "s0_archived_conv_s2d_2"} : (memref<159694848xf32>, memref<41472xf32>, memref<297369600xf32>, index) -> ()
    func.call @conv_epilogue(%s17, %s1, %c297369600) {kcert.stage = "s0_archived_conv_s2d_3"} : (memref<297369600xf32>, memref<96xf32>, index) -> ()
    func.call @pool(%s17, %s18, %c98304) {kcert.stage = "s2_archived_pool"} : (memref<297369600xf32>, memref<71663616xf32>, index) -> ()
    func.call @conv_fft_table(%ws_conv_fft_tab_32_s3, %c32) {kcert.stage = "s3_archived_conv_fft_0"} : (memref<32xf32>, index) -> ()
    func.call @conv_fft_dw(%ws_conv_fft_tab_32_s3, %ws_conv_fft_dw_864_s3, %c864) {kcert.stage = "s3_archived_conv_fft_1"} : (memref<32xf32>, memref<864xf32>, index) -> ()
    func.call @conv_fft_g(%ws_conv_fft_tab_32_s3, %ws_conv_fft_g_3456_s3, %c3456) {kcert.stage = "s3_archived_conv_fft_2"} : (memref<32xf32>, memref<3456xf32>, index) -> ()
    func.call @conv_fft_h(%ws_conv_fft_tab_32_s3, %ws_conv_fft_hr_69632_s3, %c69632) {kcert.stage = "s3_archived_conv_fft_3"} : (memref<32xf32>, memref<69632xf32>, index) -> ()
    func.call @conv_fft_d(%ws_conv_fft_tab_32_s3, %ws_conv_fft_d_1088_s3, %c1088) {kcert.stage = "s3_archived_conv_fft_4"} : (memref<32xf32>, memref<1088xf32>, index) -> ()
    func.call @conv_fft_g2(%ws_conv_fft_tab_32_s3, %ws_conv_fft_g2_1280_s3, %c1280) {kcert.stage = "s3_archived_conv_fft_5"} : (memref<32xf32>, memref<1280xf32>, index) -> ()
    func.call @conv_fft_f1(%s18, %ws_conv_fft_dw_864_s3, %ws_conv_fft_t1_84934656_s3, %c2654208, %c32, %c27) {kcert.stage = "s3_archived_conv_fft_6"} : (memref<71663616xf32>, memref<864xf32>, memref<84934656xf32>, index, index, index) -> ()
    func.call @conv_fft_f2(%ws_conv_fft_t1_84934656_s3, %ws_conv_fft_g_3456_s3, %ws_conv_fft_x1_100663296_s3, %c1572864, %c64, %c54) {kcert.stage = "s3_archived_conv_fft_7"} : (memref<84934656xf32>, memref<3456xf32>, memref<100663296xf32>, index, index, index) -> ()
    func.call @conv_fft_copy(%ws_conv_fft_x1_100663296_s3, %sv_ws_conv_fft_xt_106954752_s3_0, %c94371840) {kcert.stage = "s3_archived_conv_fft_8"} : (memref<100663296xf32>, memref<94371840xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_fft_edge(%ws_conv_fft_x1_100663296_s3, %sv_ws_conv_fft_xt_106954752_s3_94371840, %c12582912) {kcert.stage = "s3_archived_conv_fft_9"} : (memref<100663296xf32>, memref<12582912xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_fft_weight_w(%s2, %ws_conv_fft_tab_32_s3, %ws_conv_fft_w1_4177920_s3, %c24576) {kcert.stage = "s3_archived_conv_fft_10"} : (memref<614400xf32>, memref<32xf32>, memref<4177920xf32>, index) -> ()
    func.call @conv_fft_weight_h(%ws_conv_fft_w1_4177920_s3, %ws_conv_fft_g2_1280_s3, %ws_conv_fft_wt_53477376_s3, %c278528) {kcert.stage = "s3_archived_conv_fft_11"} : (memref<4177920xf32>, memref<1280xf32>, memref<53477376xf32>, index) -> ()
    func.call @conv_fft_cg(%ws_conv_fft_wt_53477376_s3, %ws_conv_fft_xt_106954752_s3, %ws_conv_fft_z_285212672_s3, %c278528, %c1024, %c192) {kcert.stage = "s3_archived_conv_fft_12"} : (memref<53477376xf32>, memref<106954752xf32>, memref<285212672xf32>, index, index, index) -> ()
    func.call @conv_fft_i1(%ws_conv_fft_hr_69632_s3, %ws_conv_fft_z_285212672_s3, %ws_conv_fft_u_285212672_s3, %c1088, %c262144, %c64) {kcert.stage = "s3_archived_conv_fft_13"} : (memref<69632xf32>, memref<285212672xf32>, memref<285212672xf32>, index, index, index) -> ()
    func.call @conv_fft_i2(%ws_conv_fft_u_285212672_s3, %ws_conv_fft_d_1088_s3, %ws_conv_fft_y1_226492416_s3, %c7077888, %c32, %c34) {kcert.stage = "s3_archived_conv_fft_14"} : (memref<285212672xf32>, memref<1088xf32>, memref<226492416xf32>, index, index, index) -> ()
    func.call @conv_fft_output(%ws_conv_fft_y1_226492416_s3, %s20, %s3, %c191102976) {kcert.stage = "s3_archived_conv_fft_15"} : (memref<226492416xf32>, memref<191102976xf32>, memref<256xf32>, index) -> ()
    func.call @pool_0(%s20, %s21, %c262144) {kcert.stage = "s5_archived_pool"} : (memref<191102976xf32>, memref<44302336xf32>, index) -> ()
    func.call @conv_wgg_weight(%s4, %ws_conv_wgg_u_0_98304_s6, %ws_conv_wgg_u_1_98304_s6, %ws_conv_wgg_u_2_98304_s6, %ws_conv_wgg_u_3_98304_s6, %ws_conv_wgg_u_4_98304_s6, %ws_conv_wgg_u_5_98304_s6, %ws_conv_wgg_u_6_98304_s6, %ws_conv_wgg_u_7_98304_s6, %ws_conv_wgg_u_8_98304_s6, %ws_conv_wgg_u_9_98304_s6, %ws_conv_wgg_u_10_98304_s6, %ws_conv_wgg_u_11_98304_s6, %ws_conv_wgg_u_12_98304_s6, %ws_conv_wgg_u_13_98304_s6, %ws_conv_wgg_u_14_98304_s6, %ws_conv_wgg_u_15_98304_s6, %c98304) {kcert.stage = "s6_archived_conv_winograd_gemm_0"} : (memref<884736xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, index) -> ()
    func.call @conv_wgg_input(%s21, %ws_conv_wgg_v_0_12845056_s6, %ws_conv_wgg_v_1_12845056_s6, %ws_conv_wgg_v_2_12845056_s6, %ws_conv_wgg_v_3_12845056_s6, %ws_conv_wgg_v_4_12845056_s6, %ws_conv_wgg_v_5_12845056_s6, %ws_conv_wgg_v_6_12845056_s6, %ws_conv_wgg_v_7_12845056_s6, %ws_conv_wgg_v_8_12845056_s6, %ws_conv_wgg_v_9_12845056_s6, %ws_conv_wgg_v_10_12845056_s6, %ws_conv_wgg_v_11_12845056_s6, %ws_conv_wgg_v_12_12845056_s6, %ws_conv_wgg_v_13_12845056_s6, %ws_conv_wgg_v_14_12845056_s6, %ws_conv_wgg_v_15_12845056_s6, %c12845056) {kcert.stage = "s6_archived_conv_winograd_gemm_1"} : (memref<44302336xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_0_98304_s6, %ws_conv_wgg_v_0_12845056_s6, %ws_conv_wgg_m_0_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_2"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_1_98304_s6, %ws_conv_wgg_v_1_12845056_s6, %ws_conv_wgg_m_1_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_3"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_2_98304_s6, %ws_conv_wgg_v_2_12845056_s6, %ws_conv_wgg_m_2_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_4"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_3_98304_s6, %ws_conv_wgg_v_3_12845056_s6, %ws_conv_wgg_m_3_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_5"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_4_98304_s6, %ws_conv_wgg_v_4_12845056_s6, %ws_conv_wgg_m_4_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_6"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_5_98304_s6, %ws_conv_wgg_v_5_12845056_s6, %ws_conv_wgg_m_5_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_7"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_6_98304_s6, %ws_conv_wgg_v_6_12845056_s6, %ws_conv_wgg_m_6_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_8"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_7_98304_s6, %ws_conv_wgg_v_7_12845056_s6, %ws_conv_wgg_m_7_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_9"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_8_98304_s6, %ws_conv_wgg_v_8_12845056_s6, %ws_conv_wgg_m_8_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_10"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_9_98304_s6, %ws_conv_wgg_v_9_12845056_s6, %ws_conv_wgg_m_9_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_11"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_10_98304_s6, %ws_conv_wgg_v_10_12845056_s6, %ws_conv_wgg_m_10_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_12"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_11_98304_s6, %ws_conv_wgg_v_11_12845056_s6, %ws_conv_wgg_m_11_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_13"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_12_98304_s6, %ws_conv_wgg_v_12_12845056_s6, %ws_conv_wgg_m_12_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_14"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_13_98304_s6, %ws_conv_wgg_v_13_12845056_s6, %ws_conv_wgg_m_13_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_15"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_14_98304_s6, %ws_conv_wgg_v_14_12845056_s6, %ws_conv_wgg_m_14_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_16"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_15_98304_s6, %ws_conv_wgg_v_15_12845056_s6, %ws_conv_wgg_m_15_19267584_s6, %c384, %c50176, %c256) {kcert.stage = "s6_archived_conv_winograd_gemm_17"} : (memref<98304xf32>, memref<12845056xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_0_19267584_s6, %ws_conv_wgg_m_1_19267584_s6, %ws_conv_wgg_m_2_19267584_s6, %ws_conv_wgg_m_3_19267584_s6, %ws_conv_wgg_m_4_19267584_s6, %ws_conv_wgg_m_5_19267584_s6, %ws_conv_wgg_m_6_19267584_s6, %ws_conv_wgg_m_7_19267584_s6, %ws_conv_wgg_m_8_19267584_s6, %ws_conv_wgg_m_9_19267584_s6, %ws_conv_wgg_m_10_19267584_s6, %ws_conv_wgg_m_11_19267584_s6, %ws_conv_wgg_m_12_19267584_s6, %ws_conv_wgg_m_13_19267584_s6, %ws_conv_wgg_m_14_19267584_s6, %ws_conv_wgg_m_15_19267584_s6, %s23, %s5, %c66453504) {kcert.stage = "s6_archived_conv_winograd_gemm_18"} : (memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<66453504xf32>, memref<384xf32>, index) -> ()
    func.call @conv_wgg_weight_0(%s6, %ws_conv_wgg_u_0_147456_s8, %ws_conv_wgg_u_1_147456_s8, %ws_conv_wgg_u_2_147456_s8, %ws_conv_wgg_u_3_147456_s8, %ws_conv_wgg_u_4_147456_s8, %ws_conv_wgg_u_5_147456_s8, %ws_conv_wgg_u_6_147456_s8, %ws_conv_wgg_u_7_147456_s8, %ws_conv_wgg_u_8_147456_s8, %ws_conv_wgg_u_9_147456_s8, %ws_conv_wgg_u_10_147456_s8, %ws_conv_wgg_u_11_147456_s8, %ws_conv_wgg_u_12_147456_s8, %ws_conv_wgg_u_13_147456_s8, %ws_conv_wgg_u_14_147456_s8, %ws_conv_wgg_u_15_147456_s8, %c147456) {kcert.stage = "s8_archived_conv_winograd_gemm_0"} : (memref<1327104xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s23, %ws_conv_wgg_v_0_19267584_s8, %ws_conv_wgg_v_1_19267584_s8, %ws_conv_wgg_v_2_19267584_s8, %ws_conv_wgg_v_3_19267584_s8, %ws_conv_wgg_v_4_19267584_s8, %ws_conv_wgg_v_5_19267584_s8, %ws_conv_wgg_v_6_19267584_s8, %ws_conv_wgg_v_7_19267584_s8, %ws_conv_wgg_v_8_19267584_s8, %ws_conv_wgg_v_9_19267584_s8, %ws_conv_wgg_v_10_19267584_s8, %ws_conv_wgg_v_11_19267584_s8, %ws_conv_wgg_v_12_19267584_s8, %ws_conv_wgg_v_13_19267584_s8, %ws_conv_wgg_v_14_19267584_s8, %ws_conv_wgg_v_15_19267584_s8, %c19267584) {kcert.stage = "s8_archived_conv_winograd_gemm_1"} : (memref<66453504xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_0_147456_s8, %ws_conv_wgg_v_0_19267584_s8, %ws_conv_wgg_m_0_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_2"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_1_147456_s8, %ws_conv_wgg_v_1_19267584_s8, %ws_conv_wgg_m_1_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_3"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_2_147456_s8, %ws_conv_wgg_v_2_19267584_s8, %ws_conv_wgg_m_2_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_4"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_3_147456_s8, %ws_conv_wgg_v_3_19267584_s8, %ws_conv_wgg_m_3_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_5"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_4_147456_s8, %ws_conv_wgg_v_4_19267584_s8, %ws_conv_wgg_m_4_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_6"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_5_147456_s8, %ws_conv_wgg_v_5_19267584_s8, %ws_conv_wgg_m_5_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_7"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_6_147456_s8, %ws_conv_wgg_v_6_19267584_s8, %ws_conv_wgg_m_6_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_8"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_7_147456_s8, %ws_conv_wgg_v_7_19267584_s8, %ws_conv_wgg_m_7_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_9"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_8_147456_s8, %ws_conv_wgg_v_8_19267584_s8, %ws_conv_wgg_m_8_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_10"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_9_147456_s8, %ws_conv_wgg_v_9_19267584_s8, %ws_conv_wgg_m_9_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_11"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_10_147456_s8, %ws_conv_wgg_v_10_19267584_s8, %ws_conv_wgg_m_10_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_12"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_11_147456_s8, %ws_conv_wgg_v_11_19267584_s8, %ws_conv_wgg_m_11_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_13"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_12_147456_s8, %ws_conv_wgg_v_12_19267584_s8, %ws_conv_wgg_m_12_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_14"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_13_147456_s8, %ws_conv_wgg_v_13_19267584_s8, %ws_conv_wgg_m_13_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_15"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_14_147456_s8, %ws_conv_wgg_v_14_19267584_s8, %ws_conv_wgg_m_14_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_16"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_15_147456_s8, %ws_conv_wgg_v_15_19267584_s8, %ws_conv_wgg_m_15_19267584_s8, %c384, %c50176, %c384) {kcert.stage = "s8_archived_conv_winograd_gemm_17"} : (memref<147456xf32>, memref<19267584xf32>, memref<19267584xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_0_19267584_s8, %ws_conv_wgg_m_1_19267584_s8, %ws_conv_wgg_m_2_19267584_s8, %ws_conv_wgg_m_3_19267584_s8, %ws_conv_wgg_m_4_19267584_s8, %ws_conv_wgg_m_5_19267584_s8, %ws_conv_wgg_m_6_19267584_s8, %ws_conv_wgg_m_7_19267584_s8, %ws_conv_wgg_m_8_19267584_s8, %ws_conv_wgg_m_9_19267584_s8, %ws_conv_wgg_m_10_19267584_s8, %ws_conv_wgg_m_11_19267584_s8, %ws_conv_wgg_m_12_19267584_s8, %ws_conv_wgg_m_13_19267584_s8, %ws_conv_wgg_m_14_19267584_s8, %ws_conv_wgg_m_15_19267584_s8, %s24, %s7, %c66453504) {kcert.stage = "s8_archived_conv_winograd_gemm_18"} : (memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<66453504xf32>, memref<384xf32>, index) -> ()
    func.call @conv_wgg_weight(%s8, %ws_conv_wgg_u_0_98304_s10, %ws_conv_wgg_u_1_98304_s10, %ws_conv_wgg_u_2_98304_s10, %ws_conv_wgg_u_3_98304_s10, %ws_conv_wgg_u_4_98304_s10, %ws_conv_wgg_u_5_98304_s10, %ws_conv_wgg_u_6_98304_s10, %ws_conv_wgg_u_7_98304_s10, %ws_conv_wgg_u_8_98304_s10, %ws_conv_wgg_u_9_98304_s10, %ws_conv_wgg_u_10_98304_s10, %ws_conv_wgg_u_11_98304_s10, %ws_conv_wgg_u_12_98304_s10, %ws_conv_wgg_u_13_98304_s10, %ws_conv_wgg_u_14_98304_s10, %ws_conv_wgg_u_15_98304_s10, %c98304) {kcert.stage = "s10_archived_conv_winograd_gemm_0"} : (memref<884736xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, memref<98304xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s24, %ws_conv_wgg_v_0_19267584_s10, %ws_conv_wgg_v_1_19267584_s10, %ws_conv_wgg_v_2_19267584_s10, %ws_conv_wgg_v_3_19267584_s10, %ws_conv_wgg_v_4_19267584_s10, %ws_conv_wgg_v_5_19267584_s10, %ws_conv_wgg_v_6_19267584_s10, %ws_conv_wgg_v_7_19267584_s10, %ws_conv_wgg_v_8_19267584_s10, %ws_conv_wgg_v_9_19267584_s10, %ws_conv_wgg_v_10_19267584_s10, %ws_conv_wgg_v_11_19267584_s10, %ws_conv_wgg_v_12_19267584_s10, %ws_conv_wgg_v_13_19267584_s10, %ws_conv_wgg_v_14_19267584_s10, %ws_conv_wgg_v_15_19267584_s10, %c19267584) {kcert.stage = "s10_archived_conv_winograd_gemm_1"} : (memref<66453504xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, memref<19267584xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_0_98304_s10, %ws_conv_wgg_v_0_19267584_s10, %ws_conv_wgg_m_0_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_2"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_1_98304_s10, %ws_conv_wgg_v_1_19267584_s10, %ws_conv_wgg_m_1_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_3"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_2_98304_s10, %ws_conv_wgg_v_2_19267584_s10, %ws_conv_wgg_m_2_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_4"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_3_98304_s10, %ws_conv_wgg_v_3_19267584_s10, %ws_conv_wgg_m_3_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_5"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_4_98304_s10, %ws_conv_wgg_v_4_19267584_s10, %ws_conv_wgg_m_4_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_6"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_5_98304_s10, %ws_conv_wgg_v_5_19267584_s10, %ws_conv_wgg_m_5_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_7"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_6_98304_s10, %ws_conv_wgg_v_6_19267584_s10, %ws_conv_wgg_m_6_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_8"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_7_98304_s10, %ws_conv_wgg_v_7_19267584_s10, %ws_conv_wgg_m_7_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_9"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_8_98304_s10, %ws_conv_wgg_v_8_19267584_s10, %ws_conv_wgg_m_8_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_10"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_9_98304_s10, %ws_conv_wgg_v_9_19267584_s10, %ws_conv_wgg_m_9_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_11"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_10_98304_s10, %ws_conv_wgg_v_10_19267584_s10, %ws_conv_wgg_m_10_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_12"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_11_98304_s10, %ws_conv_wgg_v_11_19267584_s10, %ws_conv_wgg_m_11_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_13"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_12_98304_s10, %ws_conv_wgg_v_12_19267584_s10, %ws_conv_wgg_m_12_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_14"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_13_98304_s10, %ws_conv_wgg_v_13_19267584_s10, %ws_conv_wgg_m_13_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_15"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_14_98304_s10, %ws_conv_wgg_v_14_19267584_s10, %ws_conv_wgg_m_14_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_16"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_1(%ws_conv_wgg_u_15_98304_s10, %ws_conv_wgg_v_15_19267584_s10, %ws_conv_wgg_m_15_12845056_s10, %c256, %c50176, %c384) {kcert.stage = "s10_archived_conv_winograd_gemm_17"} : (memref<98304xf32>, memref<19267584xf32>, memref<12845056xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_0_12845056_s10, %ws_conv_wgg_m_1_12845056_s10, %ws_conv_wgg_m_2_12845056_s10, %ws_conv_wgg_m_3_12845056_s10, %ws_conv_wgg_m_4_12845056_s10, %ws_conv_wgg_m_5_12845056_s10, %ws_conv_wgg_m_6_12845056_s10, %ws_conv_wgg_m_7_12845056_s10, %ws_conv_wgg_m_8_12845056_s10, %ws_conv_wgg_m_9_12845056_s10, %ws_conv_wgg_m_10_12845056_s10, %ws_conv_wgg_m_11_12845056_s10, %ws_conv_wgg_m_12_12845056_s10, %ws_conv_wgg_m_13_12845056_s10, %ws_conv_wgg_m_14_12845056_s10, %ws_conv_wgg_m_15_12845056_s10, %s25, %s9, %c44302336) {kcert.stage = "s10_archived_conv_winograd_gemm_18"} : (memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<12845056xf32>, memref<44302336xf32>, memref<256xf32>, index) -> ()
    func.call @pool_1(%s25, %s26, %c1024) {kcert.stage = "s12_archived_pool"} : (memref<44302336xf32>, memref<9437184xf32>, index) -> ()
    func.call @split_partials(%s26, %s10, %ws_s28_8388608_s13, %c2048, %c4096, %c4608) {kcert.stage = "s13_archived_gemm_splitk_0"} : (memref<9437184xf32>, memref<37748736xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s28_8388608_s13, %s28, %s11, %c1024) {kcert.stage = "s13_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<4194304xf32>, memref<4096xf32>, index) -> ()
    func.call @split_partials_0(%s28, %s12, %ws_s29_8388608_s15, %c2048, %c4096, %c2048) {kcert.stage = "s15_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<16777216xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s29_8388608_s15, %s29, %s13, %c1024) {kcert.stage = "s15_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<4194304xf32>, memref<4096xf32>, index) -> ()
    func.call @split_partials_1(%s29, %s14, %ws_s30_8192000_s17, %c8192, %c1000, %c512) {kcert.stage = "s17_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<4096000xf32>, memref<8192000xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s30_8192000_s17, %s30, %s15, %c1024) {kcert.stage = "s17_archived_gemm_splitk_1"} : (memref<8192000xf32>, memref<1024000xf32>, memref<1000xf32>, index) -> ()
    return
  }

  func.func @conv_s2d_input(%x: memref<154140672xf32>, %y: memref<159694848xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c4 = arith.constant 4 : index
    %c2 = arith.constant 2 : index
    %c226 = arith.constant 226 : index
    %c222 = arith.constant 222 : index
    %c224 = arith.constant 224 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %j = arith.remui %i, %c57 : index
      %r1 = arith.divui %i, %c57 : index
      %ii = arith.remui %r1, %c57 : index
      %r2 = arith.divui %r1, %c57 : index
      %pw = arith.remui %r2, %c4 : index
      %r3 = arith.divui %r2, %c4 : index
      %ph = arith.remui %r3, %c4 : index
      %bc = arith.divui %r3, %c4 : index
      %hs = arith.muli %ii, %c4 : index
      %hh = arith.addi %hs, %ph : index
      %ws = arith.muli %j, %c4 : index
      %ww = arith.addi %ws, %pw : index
      %loh = arith.cmpi uge, %hh, %c2 : index
      %hih = arith.cmpi ult, %hh, %c226 : index
      %inh = arith.andi %loh, %hih : i1
      %sh = arith.addi %hh, %c222 : index
      %ch = arith.remui %sh, %c224 : index
      %low = arith.cmpi uge, %ww, %c2 : index
      %hiw = arith.cmpi ult, %ww, %c226 : index
      %inw = arith.andi %low, %hiw : i1
      %sw = arith.addi %ww, %c222 : index
      %cw = arith.remui %sw, %c224 : index
      %inside = arith.andi %inh, %inw : i1
      %chan = arith.muli %bc, %c50176 : index
      %rowo = arith.muli %ch, %c224 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %cw : index
      %xl = memref.load %x[%address] : memref<154140672xf32>
      %xv = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xv, %y[%i] : memref<159694848xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_s2d_weight(%w: memref<34848xf32>, %out: memref<41472xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c11 = arith.constant 11 : index
    %c121 = arith.constant 121 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %kj = arith.remui %i, %c3 : index
      %r1 = arith.divui %i, %c3 : index
      %ki = arith.remui %r1, %c3 : index
      %r2 = arith.divui %r1, %c3 : index
      %pw = arith.remui %r2, %c4 : index
      %r3 = arith.divui %r2, %c4 : index
      %ph = arith.remui %r3, %c4 : index
      %occ = arith.divui %r3, %c4 : index
      %ks = arith.muli %ki, %c4 : index
      %kh = arith.addi %ks, %ph : index
      %ls = arith.muli %kj, %c4 : index
      %kw = arith.addi %ls, %pw : index
      %inh = arith.cmpi ult, %kh, %c11 : index
      %inw = arith.cmpi ult, %kw, %c11 : index
      %inside = arith.andi %inh, %inw : i1
      %ch = arith.remui %kh, %c11 : index
      %cw = arith.remui %kw, %c11 : index
      %a0 = arith.muli %occ, %c121 : index
      %a1 = arith.muli %ch, %c11 : index
      %a2 = arith.addi %a0, %a1 : index
      %address = arith.addi %a2, %cw : index
      %wl = memref.load %w[%address] : memref<34848xf32>
      %wv = arith.select %inside, %wl, %f00000000 : f32
      memref.store %wv, %out[%i] : memref<41472xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<159694848xf32>, %weight: memref<41472xf32>, %output: memref<297369600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 3249 : index
    %batch_stride = arith.constant 155952 : index
    %out_length = arith.constant 3025 : index
    %terms = arith.constant 432 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 55 : index
    %stride_h = arith.constant 57 : index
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
          %x = memref.load %input[%address] : memref<159694848xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<41472xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<297369600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<297369600xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3025 = arith.constant 3025 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<297369600xf32>
      %plane = arith.divui %i, %c3025 : index
      %channel = arith.remui %plane, %c96 : index
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<297369600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<297369600xf32>, %output: memref<71663616xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 55 : index
    %width = arith.constant 55 : index
    %plane = arith.constant 3025 : index
    %outputs = arith.constant 729 : index
    %inner = arith.constant 729 : index
    %outer_pitch = arith.constant 3025 : index
    %output_width = arith.constant 27 : index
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
          %loaded = memref.load %input[%address] : memref<297369600xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<71663616xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_table(%tab: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %c1 = arith.constant 1 : index
    %f3f7b14be = arith.constant 0x3F7B14BE : f32
    %c2 = arith.constant 2 : index
    %f3f6c835e = arith.constant 0x3F6C835E : f32
    %c3 = arith.constant 3 : index
    %f3f54db31 = arith.constant 0x3F54DB31 : f32
    %c4 = arith.constant 4 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %c5 = arith.constant 5 : index
    %f3f0e39da = arith.constant 0x3F0E39DA : f32
    %c6 = arith.constant 6 : index
    %f3ec3ef15 = arith.constant 0x3EC3EF15 : f32
    %c7 = arith.constant 7 : index
    %f3e47c5c2 = arith.constant 0x3E47C5C2 : f32
    %c8 = arith.constant 8 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c9 = arith.constant 9 : index
    %fbe47c5c2 = arith.constant 0xBE47C5C2 : f32
    %c10 = arith.constant 10 : index
    %fbec3ef15 = arith.constant 0xBEC3EF15 : f32
    %c11 = arith.constant 11 : index
    %fbf0e39da = arith.constant 0xBF0E39DA : f32
    %c12 = arith.constant 12 : index
    %fbf3504f3 = arith.constant 0xBF3504F3 : f32
    %c13 = arith.constant 13 : index
    %fbf54db31 = arith.constant 0xBF54DB31 : f32
    %c14 = arith.constant 14 : index
    %fbf6c835e = arith.constant 0xBF6C835E : f32
    %c15 = arith.constant 15 : index
    %fbf7b14be = arith.constant 0xBF7B14BE : f32
    %c16 = arith.constant 16 : index
    %fbf800000 = arith.constant 0xBF800000 : f32
    %c17 = arith.constant 17 : index
    %c18 = arith.constant 18 : index
    %c19 = arith.constant 19 : index
    %c20 = arith.constant 20 : index
    %c21 = arith.constant 21 : index
    %c22 = arith.constant 22 : index
    %c23 = arith.constant 23 : index
    %c24 = arith.constant 24 : index
    %c25 = arith.constant 25 : index
    %c26 = arith.constant 26 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %c29 = arith.constant 29 : index
    %c30 = arith.constant 30 : index
    %c31 = arith.constant 31 : index
    scf.for %i = %zero to %count step %one {
      %p1 = arith.cmpi eq, %i, %c1 : index
      %v1 = arith.select %p1, %f3f7b14be, %f3f800000 : f32
      %p2 = arith.cmpi eq, %i, %c2 : index
      %v2 = arith.select %p2, %f3f6c835e, %v1 : f32
      %p3 = arith.cmpi eq, %i, %c3 : index
      %v3 = arith.select %p3, %f3f54db31, %v2 : f32
      %p4 = arith.cmpi eq, %i, %c4 : index
      %v4 = arith.select %p4, %f3f3504f3, %v3 : f32
      %p5 = arith.cmpi eq, %i, %c5 : index
      %v5 = arith.select %p5, %f3f0e39da, %v4 : f32
      %p6 = arith.cmpi eq, %i, %c6 : index
      %v6 = arith.select %p6, %f3ec3ef15, %v5 : f32
      %p7 = arith.cmpi eq, %i, %c7 : index
      %v7 = arith.select %p7, %f3e47c5c2, %v6 : f32
      %p8 = arith.cmpi eq, %i, %c8 : index
      %v8 = arith.select %p8, %f00000000, %v7 : f32
      %p9 = arith.cmpi eq, %i, %c9 : index
      %v9 = arith.select %p9, %fbe47c5c2, %v8 : f32
      %p10 = arith.cmpi eq, %i, %c10 : index
      %v10 = arith.select %p10, %fbec3ef15, %v9 : f32
      %p11 = arith.cmpi eq, %i, %c11 : index
      %v11 = arith.select %p11, %fbf0e39da, %v10 : f32
      %p12 = arith.cmpi eq, %i, %c12 : index
      %v12 = arith.select %p12, %fbf3504f3, %v11 : f32
      %p13 = arith.cmpi eq, %i, %c13 : index
      %v13 = arith.select %p13, %fbf54db31, %v12 : f32
      %p14 = arith.cmpi eq, %i, %c14 : index
      %v14 = arith.select %p14, %fbf6c835e, %v13 : f32
      %p15 = arith.cmpi eq, %i, %c15 : index
      %v15 = arith.select %p15, %fbf7b14be, %v14 : f32
      %p16 = arith.cmpi eq, %i, %c16 : index
      %v16 = arith.select %p16, %fbf800000, %v15 : f32
      %p17 = arith.cmpi eq, %i, %c17 : index
      %v17 = arith.select %p17, %fbf7b14be, %v16 : f32
      %p18 = arith.cmpi eq, %i, %c18 : index
      %v18 = arith.select %p18, %fbf6c835e, %v17 : f32
      %p19 = arith.cmpi eq, %i, %c19 : index
      %v19 = arith.select %p19, %fbf54db31, %v18 : f32
      %p20 = arith.cmpi eq, %i, %c20 : index
      %v20 = arith.select %p20, %fbf3504f3, %v19 : f32
      %p21 = arith.cmpi eq, %i, %c21 : index
      %v21 = arith.select %p21, %fbf0e39da, %v20 : f32
      %p22 = arith.cmpi eq, %i, %c22 : index
      %v22 = arith.select %p22, %fbec3ef15, %v21 : f32
      %p23 = arith.cmpi eq, %i, %c23 : index
      %v23 = arith.select %p23, %fbe47c5c2, %v22 : f32
      %p24 = arith.cmpi eq, %i, %c24 : index
      %v24 = arith.select %p24, %f00000000, %v23 : f32
      %p25 = arith.cmpi eq, %i, %c25 : index
      %v25 = arith.select %p25, %f3e47c5c2, %v24 : f32
      %p26 = arith.cmpi eq, %i, %c26 : index
      %v26 = arith.select %p26, %f3ec3ef15, %v25 : f32
      %p27 = arith.cmpi eq, %i, %c27 : index
      %v27 = arith.select %p27, %f3f0e39da, %v26 : f32
      %p28 = arith.cmpi eq, %i, %c28 : index
      %v28 = arith.select %p28, %f3f3504f3, %v27 : f32
      %p29 = arith.cmpi eq, %i, %c29 : index
      %v29 = arith.select %p29, %f3f54db31, %v28 : f32
      %p30 = arith.cmpi eq, %i, %c30 : index
      %v30 = arith.select %p30, %f3f6c835e, %v29 : f32
      %p31 = arith.cmpi eq, %i, %c31 : index
      %v31 = arith.select %p31, %f3f7b14be, %v30 : f32
      memref.store %v31, %tab[%i] : memref<32xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_dw(%tab: memref<32xf32>, %out: memref<864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c27 = arith.constant 27 : index
    %c16 = arith.constant 16 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c27 : index
      %r = arith.divui %i, %c27 : index
      %part = arith.divui %r, %c16 : index
      %q = arith.remui %r, %c16 : index
      %ws = arith.addi %c, %c2 : index
      %qw = arith.muli %q, %ws : index
      %off = arith.muli %part, %c8 : index
      %a = arith.addi %qw, %off : index
      %m = arith.remui %a, %c32 : index
      %t = memref.load %tab[%m] : memref<32xf32>
      %q0 = arith.cmpi eq, %q, %zero : index
      %im = arith.cmpi eq, %part, %one : index
      %edge = arith.andi %q0, %im : i1
      %a2 = arith.muli %ws, %c16 : index
      %m2 = arith.remui %a2, %c32 : index
      %t2 = memref.load %tab[%m2] : memref<32xf32>
      %ts = arith.select %edge, %t2, %t : f32
      memref.store %ts, %out[%i] : memref<864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_g(%tab: memref<32xf32>, %out: memref<3456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c54 = arith.constant 54 : index
    %c2 = arith.constant 2 : index
    %c24 = arith.constant 24 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c54 : index
      %r = arith.divui %i, %c54 : index
      %fh = arith.divui %r, %c2 : index
      %po = arith.remui %r, %c2 : index
      %h = arith.divui %c, %c2 : index
      %pi = arith.remui %c, %c2 : index
      %hs = arith.addi %h, %c2 : index
      %fhh = arith.muli %fh, %hs : index
      %o1 = arith.muli %pi, %c24 : index
      %o2 = arith.muli %po, %c8 : index
      %a0 = arith.addi %fhh, %o1 : index
      %a = arith.addi %a0, %o2 : index
      %m = arith.remui %a, %c32 : index
      %t = memref.load %tab[%m] : memref<32xf32>
      memref.store %t, %out[%i] : memref<3456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_h(%tab: memref<32xf32>, %out: memref<69632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c32 = arith.constant 32 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c24 = arith.constant 24 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c64 : index
      %r = arith.divui %i, %c64 : index
      %ri = arith.remui %r, %c64 : index
      %po = arith.divui %ri, %c32 : index
      %oh = arith.remui %ri, %c32 : index
      %fh = arith.divui %c, %c2 : index
      %pi = arith.remui %c, %c2 : index
      %fo = arith.muli %fh, %oh : index
      %o1 = arith.muli %pi, %c8 : index
      %o2 = arith.muli %po, %c24 : index
      %a0 = arith.addi %fo, %o1 : index
      %a = arith.addi %a0, %o2 : index
      %m = arith.remui %a, %c32 : index
      %t = memref.load %tab[%m] : memref<32xf32>
      memref.store %t, %out[%i] : memref<69632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_d(%tab: memref<32xf32>, %out: memref<1088xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c34 = arith.constant 34 : index
    %c2 = arith.constant 2 : index
    %c17 = arith.constant 17 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %c15 = arith.constant 15 : index
    %f3a800000 = arith.constant 0x3A800000 : f32
    %f3b000000 = arith.constant 0x3B000000 : f32
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c34 : index
      %r = arith.divui %i, %c34 : index
      %sl = arith.divui %c, %c2 : index
      %part = arith.remui %c, %c2 : index
      %fw_s1 = arith.addi %sl, %one : index
      %fw = arith.remui %fw_s1, %c17 : index
      %fo = arith.muli %fw, %r : index
      %o1 = arith.muli %part, %c8 : index
      %a = arith.addi %fo, %o1 : index
      %m = arith.remui %a, %c32 : index
      %t = memref.load %tab[%m] : memref<32xf32>
      %edge = arith.cmpi uge, %sl, %c15 : index
      %s = arith.select %edge, %f3a800000, %f3b000000 : f32
      %sv = arith.mulf %t, %s : f32
      memref.store %sv, %out[%i] : memref<1088xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_g2(%tab: memref<32xf32>, %out: memref<1280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c4 = arith.constant 4 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c24 = arith.constant 24 : index
    %c32 = arith.constant 32 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c10 : index
      %r = arith.divui %i, %c10 : index
      %fh = arith.divui %r, %c4 : index
      %cls = arith.remui %r, %c4 : index
      %pn = arith.divui %cls, %c2 : index
      %pk = arith.remui %cls, %c2 : index
      %kh = arith.divui %c, %c2 : index
      %part = arith.remui %c, %c2 : index
      %a0 = arith.muli %fh, %kh : index
      %o1 = arith.muli %pk, %c8 : index
      %o2 = arith.muli %pn, %c24 : index
      %o3 = arith.muli %part, %c24 : index
      %a1 = arith.addi %a0, %o1 : index
      %a2 = arith.addi %a1, %o2 : index
      %a = arith.addi %a2, %o3 : index
      %m = arith.remui %a, %c32 : index
      %t = memref.load %tab[%m] : memref<32xf32>
      memref.store %t, %out[%i] : memref<1280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_f1(%a: memref<71663616xf32>, %b: memref<864xf32>, %c: memref<84934656xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pa = arith.constant 27 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 27 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %pa : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<71663616xf32>
          %bv = memref.load %b[%b_index] : memref<864xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<84934656xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_f2(%a: memref<84934656xf32>, %b: memref<3456xf32>, %c: memref<100663296xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pa = arith.constant 16 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 54 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 0 : index
    %sa = arith.constant 864 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %a_base = arith.addi %abat, %ar : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_kp = arith.muli %inner, %pa : index
          %a_index = arith.addi %a_kp, %a_base : index
          %b_base = arith.muli %column, %pb : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<84934656xf32>
          %bv = memref.load %b[%b_index] : memref<3456xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<100663296xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_copy(%x: memref<100663296xf32>, %out: memref<94371840xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c1024 = arith.constant 1024 : index
    %c2 = arith.constant 2 : index
    %c32 = arith.constant 32 : index
    %c96 = arith.constant 96 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c192 : index
      %r1 = arith.divui %i, %c192 : index
      %b = arith.remui %r1, %c1024 : index
      %f = arith.divui %r1, %c1024 : index
      %ic = arith.divui %k, %c2 : index
      %part = arith.remui %k, %c2 : index
      %sl = arith.divui %f, %c32 : index
      %fh = arith.remui %f, %c32 : index
      %q = arith.addi %sl, %one : index
      %src0 = arith.muli %b, %c96 : index
      %src1 = arith.addi %src0, %ic : index
      %src2 = arith.muli %src1, %c16 : index
      %src3 = arith.addi %src2, %q : index
      %src4 = arith.muli %src3, %c64 : index
      %src5 = arith.muli %fh, %c2 : index
      %src6 = arith.addi %src4, %src5 : index
      %src = arith.addi %src6, %part : index
      %u = memref.load %x[%src] : memref<100663296xf32>
      memref.store %u, %out[%i] : memref<94371840xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_edge(%x: memref<100663296xf32>, %out: memref<12582912xf32, strided<[1], offset: ?>>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c192 = arith.constant 192 : index
    %c1024 = arith.constant 1024 : index
    %c2 = arith.constant 2 : index
    %c32 = arith.constant 32 : index
    %c30 = arith.constant 30 : index
    %c31 = arith.constant 31 : index
    %c96 = arith.constant 96 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c192 : index
      %r1 = arith.divui %i, %c192 : index
      %b = arith.remui %r1, %c1024 : index
      %f = arith.divui %r1, %c1024 : index
      %ic = arith.divui %k, %c2 : index
      %part = arith.remui %k, %c2 : index
      %sl = arith.divui %f, %c32 : index
      %fh = arith.remui %f, %c32 : index
      %e0 = arith.addi %sl, %one : index
      %e = arith.remui %e0, %c2 : index
      %ep = arith.muli %e, %part : index
      %fu0 = arith.muli %ep, %c30 : index
      %fu1 = arith.addi %fu0, %one : index
      %fu2 = arith.muli %fh, %fu1 : index
      %fu = arith.remui %fu2, %c32 : index
      %fv0 = arith.muli %ep, %c2 : index
      %fv1 = arith.addi %fv0, %c31 : index
      %fv2 = arith.muli %fh, %fv1 : index
      %fv = arith.remui %fv2, %c32 : index
      %pu0 = arith.addi %part, %e : index
      %pu = arith.remui %pu0, %c2 : index
      %ua0 = arith.muli %b, %c96 : index
      %ua1 = arith.addi %ua0, %ic : index
      %ua2 = arith.muli %ua1, %c16 : index
      %ua3 = arith.addi %ua2, %zero : index
      %ua4 = arith.muli %ua3, %c64 : index
      %ua5 = arith.muli %fu, %c2 : index
      %ua6 = arith.addi %ua4, %ua5 : index
      %ua = arith.addi %ua6, %pu : index
      %va0 = arith.muli %b, %c96 : index
      %va1 = arith.addi %va0, %ic : index
      %va2 = arith.muli %va1, %c16 : index
      %va3 = arith.addi %va2, %zero : index
      %va4 = arith.muli %va3, %c64 : index
      %va5 = arith.muli %fv, %c2 : index
      %va6 = arith.addi %va4, %va5 : index
      %va = arith.addi %va6, %pu : index
      %u = memref.load %x[%ua] : memref<100663296xf32>
      %v = memref.load %x[%va] : memref<100663296xf32>
      %sum = arith.addf %u, %v : f32
      %dif = arith.subf %u, %v : f32
      %im = arith.cmpi eq, %part, %one : index
      %pick = arith.select %im, %dif, %sum : f32
      %hv = arith.mulf %pick, %f3f000000 : f32
      memref.store %hv, %out[%i] : memref<12582912xf32, strided<[1], offset: ?>>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_fft_weight_w(%w: memref<614400xf32>, %tab: memref<32xf32>, %out: memref<4177920xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25 = arith.constant 25 : index
    %c2 = arith.constant 2 : index
    %c5 = arith.constant 5 : index
    %c17 = arith.constant 17 : index
    %c8 = arith.constant 8 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c170 = arith.constant 170 : index
    scf.for %r = %zero to %rows step %one {
      %wo = arith.muli %r, %c25 : index
      %obase = arith.muli %r, %c170 : index
      scf.for %p = %zero to %c170 step %one {
        %sk = arith.divui %p, %c2 : index
        %part = arith.remui %p, %c2 : index
        %sl = arith.divui %sk, %c5 : index
        %khh = arith.remui %sk, %c5 : index
        %fw_s1 = arith.addi %sl, %one : index
        %fw = arith.remui %fw_s1, %c17 : index
        %off = arith.muli %part, %c8 : index
        %k0 = arith.muli %khh, %c5 : index
        %wb = arith.addi %wo, %k0 : index
        %sum = scf.for %t = %zero to %c5 step %one iter_args(%acc = %f00000000) -> (f32) {
          %fk = arith.muli %fw, %t : index
          %a = arith.addi %fk, %off : index
          %m = arith.remui %a, %c32 : index
          %cv = memref.load %tab[%m] : memref<32xf32>
          %widx = arith.addi %wb, %t : index
          %wv = memref.load %w[%widx] : memref<614400xf32>
          %next = math.fma %wv, %cv, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %out[%oidx] : memref<4177920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_weight_h(%a: memref<4177920xf32>, %g: memref<1280xf32>, %out: memref<53477376xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %c2 = arith.constant 2 : index
    %c96 = arith.constant 96 : index
    %c10 = arith.constant 10 : index
    %c17 = arith.constant 17 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c192 = arith.constant 192 : index
    scf.for %r = %zero to %rows step %one {
      %f = arith.divui %r, %c512 : index
      %nn = arith.remui %r, %c512 : index
      %pn = arith.divui %nn, %c256 : index
      %oc = arith.remui %nn, %c256 : index
      %sl = arith.divui %f, %c32 : index
      %fh = arith.remui %f, %c32 : index
      %fh4 = arith.muli %fh, %c4 : index
      %pn2 = arith.muli %pn, %c2 : index
      %cl = arith.addi %fh4, %pn2 : index
      %oo = arith.muli %oc, %c96 : index
      %obase = arith.muli %r, %c192 : index
      scf.for %p = %zero to %c192 step %one {
        %icl = arith.divui %p, %c2 : index
        %pk = arith.remui %p, %c2 : index
        %cl2 = arith.addi %cl, %pk : index
        %gb = arith.muli %cl2, %c10 : index
        %pl = arith.addi %oo, %icl : index
        %pl2 = arith.muli %pl, %c17 : index
        %pl3 = arith.addi %pl2, %sl : index
        %ab = arith.muli %pl3, %c10 : index
        %sum = scf.for %t = %zero to %c10 step %one iter_args(%acc = %f00000000) -> (f32) {
          %gidx = arith.addi %gb, %t : index
          %gv = memref.load %g[%gidx] : memref<1280xf32>
          %aidx = arith.addi %ab, %t : index
          %av = memref.load %a[%aidx] : memref<4177920xf32>
          %next = math.fma %av, %gv, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %out[%oidx] : memref<53477376xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_cg(%a: memref<53477376xf32>, %b: memref<106954752xf32>, %c: memref<285212672xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pa = arith.constant 192 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 192 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 196608 : index
    %sa = arith.constant 98304 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %arp = arith.muli %ar, %pa : index
      %a_base = arith.addi %abat, %arp : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<53477376xf32>
          %bv = memref.load %b[%b_index] : memref<106954752xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<285212672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_i1(%a: memref<69632xf32>, %b: memref<285212672xf32>, %c: memref<285212672xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pa = arith.constant 64 : index
    %n = arith.constant 262144 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 16777216 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %pa : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<69632xf32>
          %bv = memref.load %b[%b_index] : memref<285212672xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<285212672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_i2(%a: memref<285212672xf32>, %b: memref<1088xf32>, %c: memref<226492416xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pa = arith.constant 8388608 : index
    %n = arith.constant 32 : index
    %pb = arith.constant 34 : index
    %rb = arith.constant 262144 : index
    %sb = arith.constant 0 : index
    %sa = arith.constant 262144 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %a_base = arith.addi %abat, %ar : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_kp = arith.muli %inner, %pa : index
          %a_index = arith.addi %a_kp, %a_base : index
          %b_base = arith.muli %column, %pb : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<285212672xf32>
          %bv = memref.load %b[%b_index] : memref<1088xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<226492416xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_fft_output(%y: memref<226492416xf32>, %out: memref<191102976xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c27 = arith.constant 27 : index
    %c256 = arith.constant 256 : index
    %c1024 = arith.constant 1024 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c27 : index
      %r1 = arith.divui %i, %c27 : index
      %oh = arith.remui %r1, %c27 : index
      %r2 = arith.divui %r1, %c27 : index
      %ch = arith.remui %r2, %c256 : index
      %b = arith.divui %r2, %c256 : index
      %s0 = arith.muli %oh, %c256 : index
      %s1 = arith.addi %s0, %ch : index
      %s2 = arith.muli %s1, %c1024 : index
      %s3 = arith.addi %s2, %b : index
      %s4 = arith.muli %s3, %c32 : index
      %src = arith.addi %s4, %ow : index
      %v = memref.load %y[%src] : memref<226492416xf32>
      %bv = memref.load %bias[%ch] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<191102976xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<191102976xf32>, %output: memref<44302336xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 27 : index
    %width = arith.constant 27 : index
    %plane = arith.constant 729 : index
    %outputs = arith.constant 169 : index
    %inner = arith.constant 169 : index
    %outer_pitch = arith.constant 729 : index
    %output_width = arith.constant 13 : index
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
          %loaded = memref.load %input[%address] : memref<191102976xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<44302336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_weight(%w: memref<884736xf32>, %u_00: memref<98304xf32>, %u_01: memref<98304xf32>, %u_02: memref<98304xf32>, %u_03: memref<98304xf32>, %u_10: memref<98304xf32>, %u_11: memref<98304xf32>, %u_12: memref<98304xf32>, %u_13: memref<98304xf32>, %u_20: memref<98304xf32>, %u_21: memref<98304xf32>, %u_22: memref<98304xf32>, %u_23: memref<98304xf32>, %u_30: memref<98304xf32>, %u_31: memref<98304xf32>, %u_32: memref<98304xf32>, %u_33: memref<98304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %wb = arith.muli %i, %c9 : index
      %g00 = memref.load %w[%wb] : memref<884736xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<884736xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<884736xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<884736xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<884736xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<884736xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<884736xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<884736xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<884736xf32>
      %te0 = arith.addf %g00, %g20 : f32
      %tf10 = arith.addf %te0, %g10 : f32
      %t10 = arith.mulf %tf10, %f3f000000 : f32
      %tf20 = arith.subf %te0, %g10 : f32
      %t20 = arith.mulf %tf20, %f3f000000 : f32
      %te1 = arith.addf %g01, %g21 : f32
      %tf11 = arith.addf %te1, %g11 : f32
      %t11 = arith.mulf %tf11, %f3f000000 : f32
      %tf21 = arith.subf %te1, %g11 : f32
      %t21 = arith.mulf %tf21, %f3f000000 : f32
      %te2 = arith.addf %g02, %g22 : f32
      %tf12 = arith.addf %te2, %g12 : f32
      %t12 = arith.mulf %tf12, %f3f000000 : f32
      %tf22 = arith.subf %te2, %g12 : f32
      %t22 = arith.mulf %tf22, %f3f000000 : f32
      %ue0 = arith.addf %g00, %g02 : f32
      %uf01 = arith.addf %ue0, %g01 : f32
      %u01 = arith.mulf %uf01, %f3f000000 : f32
      %uf02 = arith.subf %ue0, %g01 : f32
      %u02 = arith.mulf %uf02, %f3f000000 : f32
      %ue1 = arith.addf %t10, %t12 : f32
      %uf11 = arith.addf %ue1, %t11 : f32
      %u11 = arith.mulf %uf11, %f3f000000 : f32
      %uf12 = arith.subf %ue1, %t11 : f32
      %u12 = arith.mulf %uf12, %f3f000000 : f32
      %ue2 = arith.addf %t20, %t22 : f32
      %uf21 = arith.addf %ue2, %t21 : f32
      %u21 = arith.mulf %uf21, %f3f000000 : f32
      %uf22 = arith.subf %ue2, %t21 : f32
      %u22 = arith.mulf %uf22, %f3f000000 : f32
      %ue3 = arith.addf %g20, %g22 : f32
      %uf31 = arith.addf %ue3, %g21 : f32
      %u31 = arith.mulf %uf31, %f3f000000 : f32
      %uf32 = arith.subf %ue3, %g21 : f32
      %u32 = arith.mulf %uf32, %f3f000000 : f32
      memref.store %g00, %u_00[%i] : memref<98304xf32>
      memref.store %u01, %u_01[%i] : memref<98304xf32>
      memref.store %u02, %u_02[%i] : memref<98304xf32>
      memref.store %g02, %u_03[%i] : memref<98304xf32>
      memref.store %t10, %u_10[%i] : memref<98304xf32>
      memref.store %u11, %u_11[%i] : memref<98304xf32>
      memref.store %u12, %u_12[%i] : memref<98304xf32>
      memref.store %t12, %u_13[%i] : memref<98304xf32>
      memref.store %t20, %u_20[%i] : memref<98304xf32>
      memref.store %u21, %u_21[%i] : memref<98304xf32>
      memref.store %u22, %u_22[%i] : memref<98304xf32>
      memref.store %t22, %u_23[%i] : memref<98304xf32>
      memref.store %g20, %u_30[%i] : memref<98304xf32>
      memref.store %u31, %u_31[%i] : memref<98304xf32>
      memref.store %u32, %u_32[%i] : memref<98304xf32>
      memref.store %g22, %u_33[%i] : memref<98304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input(%x: memref<44302336xf32>, %v_00: memref<12845056xf32>, %v_01: memref<12845056xf32>, %v_02: memref<12845056xf32>, %v_03: memref<12845056xf32>, %v_10: memref<12845056xf32>, %v_11: memref<12845056xf32>, %v_12: memref<12845056xf32>, %v_13: memref<12845056xf32>, %v_20: memref<12845056xf32>, %v_21: memref<12845056xf32>, %v_22: memref<12845056xf32>, %v_23: memref<12845056xf32>, %v_30: memref<12845056xf32>, %v_31: memref<12845056xf32>, %v_32: memref<12845056xf32>, %v_33: memref<12845056xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c7 = arith.constant 7 : index
    %c256 = arith.constant 256 : index
    %c169 = arith.constant 169 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c12 = arith.constant 12 : index
    %c13 = arith.constant 13 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c50176 : index
      %ic = arith.divui %i, %c50176 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c256 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c169 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c14 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c12 : index
      %ch0 = arith.remui %sh0, %c13 : index
      %oh0 = arith.muli %ch0, %c13 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c14 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c12 : index
      %ch1 = arith.remui %sh1, %c13 : index
      %oh1 = arith.muli %ch1, %c13 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c14 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c12 : index
      %ch2 = arith.remui %sh2, %c13 : index
      %oh2 = arith.muli %ch2, %c13 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c14 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c12 : index
      %ch3 = arith.remui %sh3, %c13 : index
      %oh3 = arith.muli %ch3, %c13 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c14 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c12 : index
      %cw0 = arith.remui %sw0, %c13 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c14 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c12 : index
      %cw1 = arith.remui %sw1, %c13 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c14 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c12 : index
      %cw2 = arith.remui %sw2, %c13 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c14 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c12 : index
      %cw3 = arith.remui %sw3, %c13 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<44302336xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<44302336xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<44302336xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<44302336xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<44302336xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<44302336xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<44302336xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<44302336xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<44302336xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<44302336xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<44302336xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<44302336xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<44302336xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<44302336xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<44302336xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<44302336xf32>
      %d33 = arith.select %in33, %l33, %f00000000 : f32
      %s00 = arith.subf %d00, %d20 : f32
      %s01 = arith.subf %d01, %d21 : f32
      %s02 = arith.subf %d02, %d22 : f32
      %s03 = arith.subf %d03, %d23 : f32
      %s10 = arith.addf %d10, %d20 : f32
      %s11 = arith.addf %d11, %d21 : f32
      %s12 = arith.addf %d12, %d22 : f32
      %s13 = arith.addf %d13, %d23 : f32
      %s20 = arith.subf %d20, %d10 : f32
      %s21 = arith.subf %d21, %d11 : f32
      %s22 = arith.subf %d22, %d12 : f32
      %s23 = arith.subf %d23, %d13 : f32
      %s30 = arith.subf %d10, %d30 : f32
      %s31 = arith.subf %d11, %d31 : f32
      %s32 = arith.subf %d12, %d32 : f32
      %s33 = arith.subf %d13, %d33 : f32
      %v00 = arith.subf %s00, %s02 : f32
      %v01 = arith.addf %s01, %s02 : f32
      %v02 = arith.subf %s02, %s01 : f32
      %v03 = arith.subf %s01, %s03 : f32
      %v10 = arith.subf %s10, %s12 : f32
      %v11 = arith.addf %s11, %s12 : f32
      %v12 = arith.subf %s12, %s11 : f32
      %v13 = arith.subf %s11, %s13 : f32
      %v20 = arith.subf %s20, %s22 : f32
      %v21 = arith.addf %s21, %s22 : f32
      %v22 = arith.subf %s22, %s21 : f32
      %v23 = arith.subf %s21, %s23 : f32
      %v30 = arith.subf %s30, %s32 : f32
      %v31 = arith.addf %s31, %s32 : f32
      %v32 = arith.subf %s32, %s31 : f32
      %v33 = arith.subf %s31, %s33 : f32
      memref.store %v00, %v_00[%i] : memref<12845056xf32>
      memref.store %v01, %v_01[%i] : memref<12845056xf32>
      memref.store %v02, %v_02[%i] : memref<12845056xf32>
      memref.store %v03, %v_03[%i] : memref<12845056xf32>
      memref.store %v10, %v_10[%i] : memref<12845056xf32>
      memref.store %v11, %v_11[%i] : memref<12845056xf32>
      memref.store %v12, %v_12[%i] : memref<12845056xf32>
      memref.store %v13, %v_13[%i] : memref<12845056xf32>
      memref.store %v20, %v_20[%i] : memref<12845056xf32>
      memref.store %v21, %v_21[%i] : memref<12845056xf32>
      memref.store %v22, %v_22[%i] : memref<12845056xf32>
      memref.store %v23, %v_23[%i] : memref<12845056xf32>
      memref.store %v30, %v_30[%i] : memref<12845056xf32>
      memref.store %v31, %v_31[%i] : memref<12845056xf32>
      memref.store %v32, %v_32[%i] : memref<12845056xf32>
      memref.store %v33, %v_33[%i] : memref<12845056xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane(%a: memref<98304xf32>, %b: memref<12845056xf32>, %c: memref<19267584xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 50176 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<98304xf32>
          %bv = memref.load %b[%b_index] : memref<12845056xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<19267584xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output(%m_00: memref<19267584xf32>, %m_01: memref<19267584xf32>, %m_02: memref<19267584xf32>, %m_03: memref<19267584xf32>, %m_10: memref<19267584xf32>, %m_11: memref<19267584xf32>, %m_12: memref<19267584xf32>, %m_13: memref<19267584xf32>, %m_20: memref<19267584xf32>, %m_21: memref<19267584xf32>, %m_22: memref<19267584xf32>, %m_23: memref<19267584xf32>, %m_30: memref<19267584xf32>, %m_31: memref<19267584xf32>, %m_32: memref<19267584xf32>, %m_33: memref<19267584xf32>, %out: memref<66453504xf32>, %bias: memref<384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c13 = arith.constant 13 : index
    %c384 = arith.constant 384 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c13 : index
      %r1 = arith.divui %i, %c13 : index
      %oh = arith.remui %r1, %c13 : index
      %r2 = arith.divui %r1, %c13 : index
      %ch = arith.remui %r2, %c384 : index
      %b = arith.divui %r2, %c384 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c50176 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %m_00[%mb] : memref<19267584xf32>
      %m01 = memref.load %m_01[%mb] : memref<19267584xf32>
      %m02 = memref.load %m_02[%mb] : memref<19267584xf32>
      %m03 = memref.load %m_03[%mb] : memref<19267584xf32>
      %m10 = memref.load %m_10[%mb] : memref<19267584xf32>
      %m11 = memref.load %m_11[%mb] : memref<19267584xf32>
      %m12 = memref.load %m_12[%mb] : memref<19267584xf32>
      %m13 = memref.load %m_13[%mb] : memref<19267584xf32>
      %m20 = memref.load %m_20[%mb] : memref<19267584xf32>
      %m21 = memref.load %m_21[%mb] : memref<19267584xf32>
      %m22 = memref.load %m_22[%mb] : memref<19267584xf32>
      %m23 = memref.load %m_23[%mb] : memref<19267584xf32>
      %m30 = memref.load %m_30[%mb] : memref<19267584xf32>
      %m31 = memref.load %m_31[%mb] : memref<19267584xf32>
      %m32 = memref.load %m_32[%mb] : memref<19267584xf32>
      %m33 = memref.load %m_33[%mb] : memref<19267584xf32>
      %r0e0 = arith.addf %m00, %m10 : f32
      %r00 = arith.addf %r0e0, %m20 : f32
      %r1e0 = arith.subf %m10, %m20 : f32
      %r10 = arith.subf %r1e0, %m30 : f32
      %r0e1 = arith.addf %m01, %m11 : f32
      %r01 = arith.addf %r0e1, %m21 : f32
      %r1e1 = arith.subf %m11, %m21 : f32
      %r11 = arith.subf %r1e1, %m31 : f32
      %r0e2 = arith.addf %m02, %m12 : f32
      %r02 = arith.addf %r0e2, %m22 : f32
      %r1e2 = arith.subf %m12, %m22 : f32
      %r12 = arith.subf %r1e2, %m32 : f32
      %r0e3 = arith.addf %m03, %m13 : f32
      %r03 = arith.addf %r0e3, %m23 : f32
      %r1e3 = arith.subf %m13, %m23 : f32
      %r13 = arith.subf %r1e3, %m33 : f32
      %y00e = arith.addf %r00, %r01 : f32
      %y00 = arith.addf %y00e, %r02 : f32
      %y01e = arith.subf %r01, %r02 : f32
      %y01 = arith.subf %y01e, %r03 : f32
      %y10e = arith.addf %r10, %r11 : f32
      %y10 = arith.addf %y10e, %r12 : f32
      %y11e = arith.subf %r11, %r12 : f32
      %y11 = arith.subf %y11e, %r13 : f32
      %pr = arith.remui %oh, %c2 : index
      %qr = arith.remui %ow, %c2 : index
      %p0 = arith.cmpi eq, %pr, %zero : index
      %q0 = arith.cmpi eq, %qr, %zero : index
      %yr0 = arith.select %q0, %y00, %y01 : f32
      %yr1 = arith.select %q0, %y10, %y11 : f32
      %y = arith.select %p0, %yr0, %yr1 : f32
      %bv = memref.load %bias[%ch] : memref<384xf32>
      %biased = arith.addf %y, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<66453504xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_0(%w: memref<1327104xf32>, %u_00: memref<147456xf32>, %u_01: memref<147456xf32>, %u_02: memref<147456xf32>, %u_03: memref<147456xf32>, %u_10: memref<147456xf32>, %u_11: memref<147456xf32>, %u_12: memref<147456xf32>, %u_13: memref<147456xf32>, %u_20: memref<147456xf32>, %u_21: memref<147456xf32>, %u_22: memref<147456xf32>, %u_23: memref<147456xf32>, %u_30: memref<147456xf32>, %u_31: memref<147456xf32>, %u_32: memref<147456xf32>, %u_33: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %wb = arith.muli %i, %c9 : index
      %g00 = memref.load %w[%wb] : memref<1327104xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<1327104xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<1327104xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<1327104xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<1327104xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<1327104xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<1327104xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<1327104xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<1327104xf32>
      %te0 = arith.addf %g00, %g20 : f32
      %tf10 = arith.addf %te0, %g10 : f32
      %t10 = arith.mulf %tf10, %f3f000000 : f32
      %tf20 = arith.subf %te0, %g10 : f32
      %t20 = arith.mulf %tf20, %f3f000000 : f32
      %te1 = arith.addf %g01, %g21 : f32
      %tf11 = arith.addf %te1, %g11 : f32
      %t11 = arith.mulf %tf11, %f3f000000 : f32
      %tf21 = arith.subf %te1, %g11 : f32
      %t21 = arith.mulf %tf21, %f3f000000 : f32
      %te2 = arith.addf %g02, %g22 : f32
      %tf12 = arith.addf %te2, %g12 : f32
      %t12 = arith.mulf %tf12, %f3f000000 : f32
      %tf22 = arith.subf %te2, %g12 : f32
      %t22 = arith.mulf %tf22, %f3f000000 : f32
      %ue0 = arith.addf %g00, %g02 : f32
      %uf01 = arith.addf %ue0, %g01 : f32
      %u01 = arith.mulf %uf01, %f3f000000 : f32
      %uf02 = arith.subf %ue0, %g01 : f32
      %u02 = arith.mulf %uf02, %f3f000000 : f32
      %ue1 = arith.addf %t10, %t12 : f32
      %uf11 = arith.addf %ue1, %t11 : f32
      %u11 = arith.mulf %uf11, %f3f000000 : f32
      %uf12 = arith.subf %ue1, %t11 : f32
      %u12 = arith.mulf %uf12, %f3f000000 : f32
      %ue2 = arith.addf %t20, %t22 : f32
      %uf21 = arith.addf %ue2, %t21 : f32
      %u21 = arith.mulf %uf21, %f3f000000 : f32
      %uf22 = arith.subf %ue2, %t21 : f32
      %u22 = arith.mulf %uf22, %f3f000000 : f32
      %ue3 = arith.addf %g20, %g22 : f32
      %uf31 = arith.addf %ue3, %g21 : f32
      %u31 = arith.mulf %uf31, %f3f000000 : f32
      %uf32 = arith.subf %ue3, %g21 : f32
      %u32 = arith.mulf %uf32, %f3f000000 : f32
      memref.store %g00, %u_00[%i] : memref<147456xf32>
      memref.store %u01, %u_01[%i] : memref<147456xf32>
      memref.store %u02, %u_02[%i] : memref<147456xf32>
      memref.store %g02, %u_03[%i] : memref<147456xf32>
      memref.store %t10, %u_10[%i] : memref<147456xf32>
      memref.store %u11, %u_11[%i] : memref<147456xf32>
      memref.store %u12, %u_12[%i] : memref<147456xf32>
      memref.store %t12, %u_13[%i] : memref<147456xf32>
      memref.store %t20, %u_20[%i] : memref<147456xf32>
      memref.store %u21, %u_21[%i] : memref<147456xf32>
      memref.store %u22, %u_22[%i] : memref<147456xf32>
      memref.store %t22, %u_23[%i] : memref<147456xf32>
      memref.store %g20, %u_30[%i] : memref<147456xf32>
      memref.store %u31, %u_31[%i] : memref<147456xf32>
      memref.store %u32, %u_32[%i] : memref<147456xf32>
      memref.store %g22, %u_33[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_0(%x: memref<66453504xf32>, %v_00: memref<19267584xf32>, %v_01: memref<19267584xf32>, %v_02: memref<19267584xf32>, %v_03: memref<19267584xf32>, %v_10: memref<19267584xf32>, %v_11: memref<19267584xf32>, %v_12: memref<19267584xf32>, %v_13: memref<19267584xf32>, %v_20: memref<19267584xf32>, %v_21: memref<19267584xf32>, %v_22: memref<19267584xf32>, %v_23: memref<19267584xf32>, %v_30: memref<19267584xf32>, %v_31: memref<19267584xf32>, %v_32: memref<19267584xf32>, %v_33: memref<19267584xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c7 = arith.constant 7 : index
    %c384 = arith.constant 384 : index
    %c169 = arith.constant 169 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c12 = arith.constant 12 : index
    %c13 = arith.constant 13 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c50176 : index
      %ic = arith.divui %i, %c50176 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c384 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c169 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c14 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c12 : index
      %ch0 = arith.remui %sh0, %c13 : index
      %oh0 = arith.muli %ch0, %c13 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c14 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c12 : index
      %ch1 = arith.remui %sh1, %c13 : index
      %oh1 = arith.muli %ch1, %c13 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c14 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c12 : index
      %ch2 = arith.remui %sh2, %c13 : index
      %oh2 = arith.muli %ch2, %c13 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c14 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c12 : index
      %ch3 = arith.remui %sh3, %c13 : index
      %oh3 = arith.muli %ch3, %c13 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c14 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c12 : index
      %cw0 = arith.remui %sw0, %c13 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c14 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c12 : index
      %cw1 = arith.remui %sw1, %c13 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c14 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c12 : index
      %cw2 = arith.remui %sw2, %c13 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c14 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c12 : index
      %cw3 = arith.remui %sw3, %c13 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<66453504xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<66453504xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<66453504xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<66453504xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<66453504xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<66453504xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<66453504xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<66453504xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<66453504xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<66453504xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<66453504xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<66453504xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<66453504xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<66453504xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<66453504xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<66453504xf32>
      %d33 = arith.select %in33, %l33, %f00000000 : f32
      %s00 = arith.subf %d00, %d20 : f32
      %s01 = arith.subf %d01, %d21 : f32
      %s02 = arith.subf %d02, %d22 : f32
      %s03 = arith.subf %d03, %d23 : f32
      %s10 = arith.addf %d10, %d20 : f32
      %s11 = arith.addf %d11, %d21 : f32
      %s12 = arith.addf %d12, %d22 : f32
      %s13 = arith.addf %d13, %d23 : f32
      %s20 = arith.subf %d20, %d10 : f32
      %s21 = arith.subf %d21, %d11 : f32
      %s22 = arith.subf %d22, %d12 : f32
      %s23 = arith.subf %d23, %d13 : f32
      %s30 = arith.subf %d10, %d30 : f32
      %s31 = arith.subf %d11, %d31 : f32
      %s32 = arith.subf %d12, %d32 : f32
      %s33 = arith.subf %d13, %d33 : f32
      %v00 = arith.subf %s00, %s02 : f32
      %v01 = arith.addf %s01, %s02 : f32
      %v02 = arith.subf %s02, %s01 : f32
      %v03 = arith.subf %s01, %s03 : f32
      %v10 = arith.subf %s10, %s12 : f32
      %v11 = arith.addf %s11, %s12 : f32
      %v12 = arith.subf %s12, %s11 : f32
      %v13 = arith.subf %s11, %s13 : f32
      %v20 = arith.subf %s20, %s22 : f32
      %v21 = arith.addf %s21, %s22 : f32
      %v22 = arith.subf %s22, %s21 : f32
      %v23 = arith.subf %s21, %s23 : f32
      %v30 = arith.subf %s30, %s32 : f32
      %v31 = arith.addf %s31, %s32 : f32
      %v32 = arith.subf %s32, %s31 : f32
      %v33 = arith.subf %s31, %s33 : f32
      memref.store %v00, %v_00[%i] : memref<19267584xf32>
      memref.store %v01, %v_01[%i] : memref<19267584xf32>
      memref.store %v02, %v_02[%i] : memref<19267584xf32>
      memref.store %v03, %v_03[%i] : memref<19267584xf32>
      memref.store %v10, %v_10[%i] : memref<19267584xf32>
      memref.store %v11, %v_11[%i] : memref<19267584xf32>
      memref.store %v12, %v_12[%i] : memref<19267584xf32>
      memref.store %v13, %v_13[%i] : memref<19267584xf32>
      memref.store %v20, %v_20[%i] : memref<19267584xf32>
      memref.store %v21, %v_21[%i] : memref<19267584xf32>
      memref.store %v22, %v_22[%i] : memref<19267584xf32>
      memref.store %v23, %v_23[%i] : memref<19267584xf32>
      memref.store %v30, %v_30[%i] : memref<19267584xf32>
      memref.store %v31, %v_31[%i] : memref<19267584xf32>
      memref.store %v32, %v_32[%i] : memref<19267584xf32>
      memref.store %v33, %v_33[%i] : memref<19267584xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane_0(%a: memref<147456xf32>, %b: memref<19267584xf32>, %c: memref<19267584xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 50176 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<147456xf32>
          %bv = memref.load %b[%b_index] : memref<19267584xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<19267584xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_gemm_plane_1(%a: memref<98304xf32>, %b: memref<19267584xf32>, %c: memref<12845056xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 50176 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<98304xf32>
          %bv = memref.load %b[%b_index] : memref<19267584xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<12845056xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_0(%m_00: memref<12845056xf32>, %m_01: memref<12845056xf32>, %m_02: memref<12845056xf32>, %m_03: memref<12845056xf32>, %m_10: memref<12845056xf32>, %m_11: memref<12845056xf32>, %m_12: memref<12845056xf32>, %m_13: memref<12845056xf32>, %m_20: memref<12845056xf32>, %m_21: memref<12845056xf32>, %m_22: memref<12845056xf32>, %m_23: memref<12845056xf32>, %m_30: memref<12845056xf32>, %m_31: memref<12845056xf32>, %m_32: memref<12845056xf32>, %m_33: memref<12845056xf32>, %out: memref<44302336xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c13 = arith.constant 13 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c13 : index
      %r1 = arith.divui %i, %c13 : index
      %oh = arith.remui %r1, %c13 : index
      %r2 = arith.divui %r1, %c13 : index
      %ch = arith.remui %r2, %c256 : index
      %b = arith.divui %r2, %c256 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c50176 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %m_00[%mb] : memref<12845056xf32>
      %m01 = memref.load %m_01[%mb] : memref<12845056xf32>
      %m02 = memref.load %m_02[%mb] : memref<12845056xf32>
      %m03 = memref.load %m_03[%mb] : memref<12845056xf32>
      %m10 = memref.load %m_10[%mb] : memref<12845056xf32>
      %m11 = memref.load %m_11[%mb] : memref<12845056xf32>
      %m12 = memref.load %m_12[%mb] : memref<12845056xf32>
      %m13 = memref.load %m_13[%mb] : memref<12845056xf32>
      %m20 = memref.load %m_20[%mb] : memref<12845056xf32>
      %m21 = memref.load %m_21[%mb] : memref<12845056xf32>
      %m22 = memref.load %m_22[%mb] : memref<12845056xf32>
      %m23 = memref.load %m_23[%mb] : memref<12845056xf32>
      %m30 = memref.load %m_30[%mb] : memref<12845056xf32>
      %m31 = memref.load %m_31[%mb] : memref<12845056xf32>
      %m32 = memref.load %m_32[%mb] : memref<12845056xf32>
      %m33 = memref.load %m_33[%mb] : memref<12845056xf32>
      %r0e0 = arith.addf %m00, %m10 : f32
      %r00 = arith.addf %r0e0, %m20 : f32
      %r1e0 = arith.subf %m10, %m20 : f32
      %r10 = arith.subf %r1e0, %m30 : f32
      %r0e1 = arith.addf %m01, %m11 : f32
      %r01 = arith.addf %r0e1, %m21 : f32
      %r1e1 = arith.subf %m11, %m21 : f32
      %r11 = arith.subf %r1e1, %m31 : f32
      %r0e2 = arith.addf %m02, %m12 : f32
      %r02 = arith.addf %r0e2, %m22 : f32
      %r1e2 = arith.subf %m12, %m22 : f32
      %r12 = arith.subf %r1e2, %m32 : f32
      %r0e3 = arith.addf %m03, %m13 : f32
      %r03 = arith.addf %r0e3, %m23 : f32
      %r1e3 = arith.subf %m13, %m23 : f32
      %r13 = arith.subf %r1e3, %m33 : f32
      %y00e = arith.addf %r00, %r01 : f32
      %y00 = arith.addf %y00e, %r02 : f32
      %y01e = arith.subf %r01, %r02 : f32
      %y01 = arith.subf %y01e, %r03 : f32
      %y10e = arith.addf %r10, %r11 : f32
      %y10 = arith.addf %y10e, %r12 : f32
      %y11e = arith.subf %r11, %r12 : f32
      %y11 = arith.subf %y11e, %r13 : f32
      %pr = arith.remui %oh, %c2 : index
      %qr = arith.remui %ow, %c2 : index
      %p0 = arith.cmpi eq, %pr, %zero : index
      %q0 = arith.cmpi eq, %qr, %zero : index
      %yr0 = arith.select %q0, %y00, %y01 : f32
      %yr1 = arith.select %q0, %y10, %y11 : f32
      %y = arith.select %p0, %yr0, %yr1 : f32
      %bv = memref.load %bias[%ch] : memref<256xf32>
      %biased = arith.addf %y, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<44302336xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_1(%input: memref<44302336xf32>, %output: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 13 : index
    %width = arith.constant 13 : index
    %plane = arith.constant 169 : index
    %outputs = arith.constant 36 : index
    %inner = arith.constant 9216 : index
    %outer_pitch = arith.constant 43264 : index
    %output_width = arith.constant 6 : index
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
          %channel = arith.divui %position, %outputs : index
          %local_out = arith.remui %position, %outputs : index
          %channel_base = arith.muli %channel, %plane : index
          %plane_base = arith.addi %base, %channel_base : index
          %row = arith.divui %local_out, %output_width : index
          %column = arith.remui %local_out, %output_width : index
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
          %address = arith.addi %plane_base, %local : index
          %loaded = memref.load %input[%address] : memref<44302336xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<9437184xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials(%a: memref<9437184xf32>, %b: memref<37748736xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 9216 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 9216 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 4608 : index
    %sa = arith.constant 4608 : index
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
          %av = memref.load %a[%a_index] : memref<9437184xf32>
          %bv = memref.load %b[%b_index] : memref<37748736xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<8388608xf32>, %out: memref<4194304xf32>, %bias: memref<4096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 4096 : index
    %slice_pitch = arith.constant 4194304 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<8388608xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<4096xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %p1 = arith.cmpf ole, %t0, %f0 : f32
        %t1 = arith.select %p1, %f0, %t0 : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t1, %out[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_0(%a: memref<4194304xf32>, %b: memref<16777216xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 4096 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 2048 : index
    %sa = arith.constant 2048 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<16777216xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_1(%a: memref<4194304xf32>, %b: memref<4096000xf32>, %c: memref<8192000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 4096 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 512 : index
    %sa = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<4096000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8192000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_0(%w: memref<8192000xf32>, %out: memref<1024000xf32>, %bias: memref<1000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 8 : index
    %n = arith.constant 1000 : index
    %slice_pitch = arith.constant 1024000 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<8192000xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<1000xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<1024000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
