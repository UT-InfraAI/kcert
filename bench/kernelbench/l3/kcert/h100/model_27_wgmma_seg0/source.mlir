module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s44: memref<1204224xf32>, %s0: memref<1728xf32>, %s1: memref<64xf32>, %s28: memref<1xi64>, %s31: memref<1xi64>, %s34: memref<1xi64>, %s37: memref<1xi64>, %s40: memref<1xi64>, %s43: memref<1xi64>, %s26: memref<64xf32>, %s27: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<64xf32>, %s4: memref<36864xf32>, %s5: memref<64xf32>, %s29: memref<64xf32>, %s30: memref<64xf32>, %s6: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<73728xf32>, %s9: memref<128xf32>, %s32: memref<128xf32>, %s33: memref<128xf32>, %s10: memref<128xf32>, %s11: memref<128xf32>, %s12: memref<147456xf32>, %s13: memref<128xf32>, %s35: memref<128xf32>, %s36: memref<128xf32>, %s14: memref<128xf32>, %s15: memref<128xf32>, %s16: memref<294912xf32>, %s17: memref<256xf32>, %s38: memref<256xf32>, %s39: memref<256xf32>, %s18: memref<256xf32>, %s19: memref<256xf32>, %s20: memref<589824xf32>, %s21: memref<256xf32>, %s41: memref<256xf32>, %s42: memref<256xf32>, %s22: memref<256xf32>, %s23: memref<256xf32>, %s87: memref<2048xf32>, %s24: memref<2560xf32>, %s88: memref<80xf32>, %s25: memref<10xf32>) {
    %c512 = arith.constant 512 : index
    %c25690112 = arith.constant 25690112 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c401408 = arith.constant 401408 : index
    %c1024 = arith.constant 1024 : index
    %c6422528 = arith.constant 6422528 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c12845056 = arith.constant 12845056 : index
    %c3211264 = arith.constant 3211264 : index
    %c2048 = arith.constant 2048 : index
    %c1605632 = arith.constant 1605632 : index
    %c16 = arith.constant 16 : index
    %c10 = arith.constant 10 : index
    %c8 = arith.constant 8 : index
    %s45 = memref.alloc() : memref<25690112xf32>
    %ws_bn_65536_a_s2 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s2 = memref.alloc() : memref<65536xf32>
    %s48 = memref.alloc() : memref<64xf32>
    %s49 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s50 = memref.alloc() : memref<25690112xf32>
    %ws_nhwc_s50_v1 = memref.alloc() : memref<25690112xf32>
    %ws_conv_nhwc_krsc_36864_s5 = memref.alloc() : memref<36864xf32>
    %s51 = memref.alloc() : memref<25690112xf32>
    %ws_bn_65536_a_s6 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s6 = memref.alloc() : memref<65536xf32>
    %s54 = memref.alloc() : memref<64xf32>
    %s55 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s6 = memref.alloc() : memref<64xf32>
    %s56 = memref.alloc() : memref<25690112xf32>
    %s57 = memref.alloc() : memref<6422528xf32>
    %ws_conv_nhwc_krsc_73728_s10 = memref.alloc() : memref<73728xf32>
    %s59 = memref.alloc() : memref<12845056xf32>
    %ws_bn_32768_a_s11 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s11 = memref.alloc() : memref<32768xf32>
    %s62 = memref.alloc() : memref<128xf32>
    %s63 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s11 = memref.alloc() : memref<128xf32>
    %s64 = memref.alloc() : memref<12845056xf32>
    %ws_conv_nhwc_krsc_147456_s14 = memref.alloc() : memref<147456xf32>
    %s65 = memref.alloc() : memref<12845056xf32>
    %ws_bn_32768_a_s15 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s15 = memref.alloc() : memref<32768xf32>
    %s68 = memref.alloc() : memref<128xf32>
    %s69 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s15 = memref.alloc() : memref<128xf32>
    %s70 = memref.alloc() : memref<12845056xf32>
    %s71 = memref.alloc() : memref<3211264xf32>
    %ws_conv_nhwc_krsc_294912_s19 = memref.alloc() : memref<294912xf32>
    %ws_conv_nhwc_prebias_6422528_s19 = memref.alloc() : memref<6422528xf32>
    %s73 = memref.alloc() : memref<6422528xf32>
    %s76 = memref.alloc() : memref<256xf32>
    %s77 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s20 = memref.alloc() : memref<256xf32>
    %s78 = memref.alloc() : memref<6422528xf32>
    %ws_conv_nhwc_krsc_589824_s23 = memref.alloc() : memref<589824xf32>
    %ws_conv_nhwc_prebias_6422528_s23 = memref.alloc() : memref<6422528xf32>
    %s79 = memref.alloc() : memref<6422528xf32>
    %s82 = memref.alloc() : memref<256xf32>
    %s83 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s24 = memref.alloc() : memref<256xf32>
    %s84 = memref.alloc() : memref<6422528xf32>
    %s85 = memref.alloc() : memref<1605632xf32>
    %ws_nchw_s85_v2 = memref.alloc() : memref<1605632xf32>
    %ws_reduce_32768_partial_s28 = memref.alloc() : memref<32768xf32>
    %ws_s88_160_s29 = memref.alloc() : memref<160xf32>
    func.call @conv2d(%s44, %s0, %s45, %c512) {kcert.stage = "s0_archived_conv_tf32_0"} : (memref<1204224xf32>, memref<1728xf32>, memref<25690112xf32>, index) -> ()
    func.call @conv_epilogue(%s45, %s1, %c25690112) {kcert.stage = "s0_archived_conv_tf32_1"} : (memref<25690112xf32>, memref<64xf32>, index) -> ()
    func.call @tensor_op(%s28, %s31, %s34, %s37, %s40, %s43, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s45, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s45, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %s48, %s49, %ws_bn_64_var_s2, %s26, %s27, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s45, %s48, %s49, %s2, %s3, %s50, %c25690112) {kcert.stage = "s3_archived_bn_apply"} : (memref<25690112xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<25690112xf32>, index) -> ()
    func.call @to_nhwc(%s50, %ws_nhwc_s50_v1, %c401408) {kcert.stage = "s5_nhwc_conv_wgmma_0"} : (memref<25690112xf32>, memref<25690112xf32>, index) -> ()
    func.call @to_krsc(%s4, %ws_conv_nhwc_krsc_36864_s5) {kcert.stage = "s5_nhwc_conv_wgmma_1"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_0(%ws_nhwc_s50_v1, %ws_conv_nhwc_krsc_36864_s5, %s5, %s51, %c512) {kcert.stage = "s5_nhwc_conv_wgmma_2"} : (memref<25690112xf32>, memref<36864xf32>, memref<64xf32>, memref<25690112xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s51, %ws_bn_65536_a_s6, %ws_bn_65536_b_s6, %c1024) {kcert.stage = "s6_nhwc_bn_stats_0"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s51, %ws_bn_65536_a_s6, %ws_bn_65536_b_s6, %s54, %s55, %ws_bn_64_var_s6, %s29, %s30, %c64) {kcert.stage = "s6_nhwc_bn_stats_1"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s51, %s54, %s55, %s6, %s7, %s56, %c25690112) {kcert.stage = "s7_nhwc_bn_apply"} : (memref<25690112xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<25690112xf32>, index) -> ()
    func.call @nhwc_max_pool(%s56, %s57, %c6422528) {kcert.stage = "s9_nhwc_max_pool"} : (memref<25690112xf32>, memref<6422528xf32>, index) -> ()
    func.call @to_krsc_0(%s8, %ws_conv_nhwc_krsc_73728_s10) {kcert.stage = "s10_nhwc_conv_wgmma_0"} : (memref<73728xf32>, memref<73728xf32>) -> ()
    func.call @conv2d_1(%s57, %ws_conv_nhwc_krsc_73728_s10, %s9, %s59, %c1024) {kcert.stage = "s10_nhwc_conv_wgmma_1"} : (memref<6422528xf32>, memref<73728xf32>, memref<128xf32>, memref<12845056xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s59, %ws_bn_32768_a_s11, %ws_bn_32768_b_s11, %c256) {kcert.stage = "s11_nhwc_bn_stats_0"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s59, %ws_bn_32768_a_s11, %ws_bn_32768_b_s11, %s62, %s63, %ws_bn_128_var_s11, %s32, %s33, %c128) {kcert.stage = "s11_nhwc_bn_stats_1"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_1(%s59, %s62, %s63, %s10, %s11, %s64, %c12845056) {kcert.stage = "s12_nhwc_bn_apply"} : (memref<12845056xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<12845056xf32>, index) -> ()
    func.call @to_krsc_1(%s12, %ws_conv_nhwc_krsc_147456_s14) {kcert.stage = "s14_nhwc_conv_wgmma_0"} : (memref<147456xf32>, memref<147456xf32>) -> ()
    func.call @conv2d_2(%s64, %ws_conv_nhwc_krsc_147456_s14, %s13, %s65, %c1024) {kcert.stage = "s14_nhwc_conv_wgmma_1"} : (memref<12845056xf32>, memref<147456xf32>, memref<128xf32>, memref<12845056xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s65, %ws_bn_32768_a_s15, %ws_bn_32768_b_s15, %c256) {kcert.stage = "s15_nhwc_bn_stats_0"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s65, %ws_bn_32768_a_s15, %ws_bn_32768_b_s15, %s68, %s69, %ws_bn_128_var_s15, %s35, %s36, %c128) {kcert.stage = "s15_nhwc_bn_stats_1"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_1(%s65, %s68, %s69, %s14, %s15, %s70, %c12845056) {kcert.stage = "s16_nhwc_bn_apply"} : (memref<12845056xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<12845056xf32>, index) -> ()
    func.call @nhwc_max_pool_0(%s70, %s71, %c3211264) {kcert.stage = "s18_nhwc_max_pool"} : (memref<12845056xf32>, memref<3211264xf32>, index) -> ()
    func.call @to_krsc_2(%s16, %ws_conv_nhwc_krsc_294912_s19) {kcert.stage = "s19_nhwc_conv_wgmma_0"} : (memref<294912xf32>, memref<294912xf32>) -> ()
    func.call @conv2d_3(%s71, %ws_conv_nhwc_krsc_294912_s19, %ws_conv_nhwc_prebias_6422528_s19, %c2048) {kcert.stage = "s19_nhwc_conv_wgmma_1"} : (memref<3211264xf32>, memref<294912xf32>, memref<6422528xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_6422528_s19, %s17, %s73, %c6422528) {kcert.stage = "s19_nhwc_conv_wgmma_2"} : (memref<6422528xf32>, memref<256xf32>, memref<6422528xf32>, index) -> ()
    func.call @bn_stats(%s73, %s76, %s77, %ws_bn_256_var_s20, %s38, %s39, %c256) {kcert.stage = "s20_nhwc_bn_stats_cta"} : (memref<6422528xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_2(%s73, %s76, %s77, %s18, %s19, %s78, %c6422528) {kcert.stage = "s21_nhwc_bn_apply"} : (memref<6422528xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<6422528xf32>, index) -> ()
    func.call @to_krsc_3(%s20, %ws_conv_nhwc_krsc_589824_s23) {kcert.stage = "s23_nhwc_conv_wgmma_0"} : (memref<589824xf32>, memref<589824xf32>) -> ()
    func.call @conv2d_4(%s78, %ws_conv_nhwc_krsc_589824_s23, %ws_conv_nhwc_prebias_6422528_s23, %c2048) {kcert.stage = "s23_nhwc_conv_wgmma_1"} : (memref<6422528xf32>, memref<589824xf32>, memref<6422528xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_6422528_s23, %s21, %s79, %c6422528) {kcert.stage = "s23_nhwc_conv_wgmma_2"} : (memref<6422528xf32>, memref<256xf32>, memref<6422528xf32>, index) -> ()
    func.call @bn_stats(%s79, %s82, %s83, %ws_bn_256_var_s24, %s41, %s42, %c256) {kcert.stage = "s24_nhwc_bn_stats_cta"} : (memref<6422528xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_3(%s79, %s82, %s83, %s22, %s23, %s84, %c6422528) {kcert.stage = "s25_nhwc_bn_apply"} : (memref<6422528xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<6422528xf32>, index) -> ()
    func.call @nhwc_max_pool_1(%s84, %s85, %c1605632) {kcert.stage = "s27_nhwc_max_pool"} : (memref<6422528xf32>, memref<1605632xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s85, %ws_nchw_s85_v2, %c1605632) {kcert.stage = "s28_archived_pool_0"} : (memref<1605632xf32>, memref<1605632xf32>, index) -> ()
    func.call @reduce(%ws_nchw_s85_v2, %ws_reduce_32768_partial_s28, %c2048) {kcert.stage = "s28_archived_pool_1"} : (memref<1605632xf32>, memref<32768xf32>, index) -> ()
    func.call @reduce_0(%ws_reduce_32768_partial_s28, %s87, %c1) {kcert.stage = "s28_archived_pool_2"} : (memref<32768xf32>, memref<2048xf32>, index) -> ()
    func.call @split_partials(%s87, %s24, %ws_s88_160_s29, %c16, %c10, %c128) {kcert.stage = "s29_addmm_0"} : (memref<2048xf32>, memref<2560xf32>, memref<160xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s88_160_s29, %s88, %s25, %c8) {kcert.stage = "s29_addmm_1"} : (memref<160xf32>, memref<80xf32>, memref<10xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<1204224xf32>, %weight: memref<1728xf32>, %output: memref<25690112xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 27 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 224 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 224 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 223 : index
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
          %x = memref.load %input[%address] : memref<1204224xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1728xf32>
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
        memref.store %sum, %output[%out_index] : memref<25690112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<25690112xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<25690112xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<25690112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar0 = arith.constant 1 : i64
    %scalar1 = arith.constant 1 : i64
    %scalar2 = arith.constant 1 : i64
    %scalar3 = arith.constant 1 : i64
    %scalar4 = arith.constant 1 : i64
    %scalar5 = arith.constant 1 : i64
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
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<25690112xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 3211264 : index
    %chunk = arith.constant 392 : index
    %chunks = arith.constant 1024 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<25690112xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<25690112xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<65536xf32>
        memref.store %t2, %partial2[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<25690112xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 1024 : index
    %hw = arith.constant 50176 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48C40000 : f32
    %fdegrees = arith.constant 0x48C3FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<25690112xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<65536xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<65536xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<64xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<64xf32>
        memref.store %var, %variance[%slot_index] : memref<64xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<64xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<64xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<64xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply(%x: memref<25690112xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<25690112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<25690112xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<25690112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<25690112xf32>, %nhwc: memref<25690112xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 50176 : index
    %bstride = arith.constant 3211264 : index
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
          %x = memref.load %input[%addr] : memref<25690112xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<25690112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc(%weight: memref<36864xf32>, %krsc: memref<36864xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 36864 : index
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
      %w = memref.load %weight[%index] : memref<36864xf32>
      memref.store %w, %krsc[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<25690112xf32>, %weight: memref<36864xf32>, %conv_bias: memref<64xf32>, %output: memref<25690112xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3211264 : index
    %batch_stride = arith.constant 3211264 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 14336 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 14399 : index
    %extent_w = arith.constant 14336 : index
    %shift_w = arith.constant 14272 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 25690112 : index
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
          %x = memref.load %input[%address] : memref<25690112xf32>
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
        %bv = memref.load %conv_bias[%channel] : memref<64xf32>
        %biased = arith.addf %sum, %bv : f32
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
          memref.store %biased, %output[%store_address] : memref<25690112xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<25690112xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 3211264 : index
    %channels = arith.constant 64 : index
    %chunk = arith.constant 392 : index
    %chunks = arith.constant 1024 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<25690112xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<25690112xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<65536xf32>
        memref.store %t2, %partial2[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<25690112xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 1024 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48C40000 : f32
    %fdegrees = arith.constant 0x48C3FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %x[%channel] : memref<25690112xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<65536xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<65536xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<64xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<64xf32>
        memref.store %var, %variance[%slot_index] : memref<64xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<64xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<64xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<64xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_0(%x: memref<25690112xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<25690112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<25690112xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<25690112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool(%x: memref<25690112xf32>, %out: memref<6422528xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c112 = arith.constant 112 : index
    %c224 = arith.constant 224 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c64 : index
      %pix = arith.divui %i, %c64 : index
      %ox = arith.remui %pix, %c112 : index
      %r1 = arith.divui %pix, %c112 : index
      %oy = arith.remui %r1, %c112 : index
      %b = arith.divui %r1, %c112 : index
      %b_h = arith.muli %b, %c224 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c224 : index
      %cy_0 = arith.remui %py_0, %c224 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c224 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c224 : index
      %cx_0_0 = arith.remui %px_0_0, %c224 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c64 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<25690112xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c224 : index
      %cx_0_1 = arith.remui %px_0_1, %c224 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c64 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<25690112xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c224 : index
      %cy_1 = arith.remui %py_1, %c224 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c224 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c224 : index
      %cx_1_0 = arith.remui %px_1_0, %c224 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c64 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<25690112xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_1 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_1 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c224 : index
      %cx_1_1 = arith.remui %px_1_1, %c224 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c64 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<25690112xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      memref.store %m_1_1, %out[%i] : memref<6422528xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_0(%weight: memref<73728xf32>, %krsc: memref<73728xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 73728 : index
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
      %w = memref.load %weight[%index] : memref<73728xf32>
      memref.store %w, %krsc[%i] : memref<73728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<6422528xf32>, %weight: memref<73728xf32>, %conv_bias: memref<128xf32>, %output: memref<12845056xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 802816 : index
    %batch_stride = arith.constant 802816 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 112 : index
    %extent_h = arith.constant 112 : index
    %shift_h = arith.constant 111 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 7231 : index
    %extent_w = arith.constant 7168 : index
    %shift_w = arith.constant 7104 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 12845056 : index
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
          %x = memref.load %input[%address] : memref<6422528xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<73728xf32>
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
          memref.store %biased, %output[%store_address] : memref<12845056xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<12845056xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 1605632 : index
    %channels = arith.constant 128 : index
    %chunk = arith.constant 392 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 32 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<12845056xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<12845056xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<32768xf32>
        memref.store %t2, %partial2[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<12845056xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47C40000 : f32
    %fdegrees = arith.constant 0x47C3FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %x[%channel] : memref<12845056xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<32768xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<32768xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<128xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<128xf32>
        memref.store %var, %variance[%slot_index] : memref<128xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<128xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<128xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<128xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_1(%x: memref<12845056xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<12845056xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<12845056xf32>
      %mean = memref.load %save_mean[%channel] : memref<128xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<128xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<128xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<128xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<12845056xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_1(%weight: memref<147456xf32>, %krsc: memref<147456xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 147456 : index
    %channels = arith.constant 128 : index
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

  func.func @conv2d_2(%input: memref<12845056xf32>, %weight: memref<147456xf32>, %conv_bias: memref<128xf32>, %output: memref<12845056xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1605632 : index
    %batch_stride = arith.constant 1605632 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 1152 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 14336 : index
    %step_w = arith.constant 128 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 112 : index
    %extent_h = arith.constant 112 : index
    %shift_h = arith.constant 111 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 14463 : index
    %extent_w = arith.constant 14336 : index
    %shift_w = arith.constant 14208 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 12845056 : index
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
          %x = memref.load %input[%address] : memref<12845056xf32>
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
        %bv = memref.load %conv_bias[%channel] : memref<128xf32>
        %biased = arith.addf %sum, %bv : f32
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
          memref.store %biased, %output[%store_address] : memref<12845056xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_max_pool_0(%x: memref<12845056xf32>, %out: memref<3211264xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c56 = arith.constant 56 : index
    %c112 = arith.constant 112 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c128 : index
      %pix = arith.divui %i, %c128 : index
      %ox = arith.remui %pix, %c56 : index
      %r1 = arith.divui %pix, %c56 : index
      %oy = arith.remui %r1, %c56 : index
      %b = arith.divui %r1, %c56 : index
      %b_h = arith.muli %b, %c112 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c112 : index
      %cy_0 = arith.remui %py_0, %c112 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c112 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c112 : index
      %cx_0_0 = arith.remui %px_0_0, %c112 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c128 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<12845056xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c112 : index
      %cx_0_1 = arith.remui %px_0_1, %c112 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c128 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<12845056xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c112 : index
      %cy_1 = arith.remui %py_1, %c112 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c112 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c112 : index
      %cx_1_0 = arith.remui %px_1_0, %c112 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c128 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<12845056xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_1 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_1 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c112 : index
      %cx_1_1 = arith.remui %px_1_1, %c112 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c128 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<12845056xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      memref.store %m_1_1, %out[%i] : memref<3211264xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_2(%weight: memref<294912xf32>, %krsc: memref<294912xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 294912 : index
    %channels = arith.constant 128 : index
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
      %w = memref.load %weight[%index] : memref<294912xf32>
      memref.store %w, %krsc[%i] : memref<294912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<3211264xf32>, %weight: memref<294912xf32>, %output: memref<6422528xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 401408 : index
    %batch_stride = arith.constant 401408 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 1152 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 7168 : index
    %step_w = arith.constant 128 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 56 : index
    %extent_h = arith.constant 56 : index
    %shift_h = arith.constant 55 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 7295 : index
    %extent_w = arith.constant 7168 : index
    %shift_w = arith.constant 7040 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 6422528 : index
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
          %x = memref.load %input[%address] : memref<3211264xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<294912xf32>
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
          memref.store %stored, %output[%store_address] : memref<6422528xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail(%src: memref<6422528xf32>, %bias: memref<256xf32>, %dst: memref<6422528xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cOC = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %cOC : index
      %x = memref.load %src[%i] : memref<6422528xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<6422528xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats(%x: memref<6422528xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 802816 : index
    %channels = arith.constant 256 : index
    %d = arith.constant 25088 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46C40000 : f32
    %fdegrees = arith.constant 0x46C3FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<6422528xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<6422528xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<256xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<256xf32>
        memref.store %var, %variance[%slot_index] : memref<256xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<256xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<256xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<256xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<256xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_2(%x: memref<6422528xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<6422528xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<6422528xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      %rna_b = arith.bitcast %tail0 : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<6422528xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_3(%weight: memref<589824xf32>, %krsc: memref<589824xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 589824 : index
    %channels = arith.constant 256 : index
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
      %w = memref.load %weight[%index] : memref<589824xf32>
      memref.store %w, %krsc[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<6422528xf32>, %weight: memref<589824xf32>, %output: memref<6422528xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 802816 : index
    %batch_stride = arith.constant 802816 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 2304 : index
    %taps = arith.constant 2304 : index
    %kernel_w = arith.constant 768 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 14336 : index
    %step_w = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 56 : index
    %extent_h = arith.constant 56 : index
    %shift_h = arith.constant 55 : index
    %pad_w = arith.constant 256 : index
    %limit_w = arith.constant 14591 : index
    %extent_w = arith.constant 14336 : index
    %shift_w = arith.constant 14080 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 6422528 : index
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
          %x = memref.load %input[%address] : memref<6422528xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<589824xf32>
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
          memref.store %stored, %output[%store_address] : memref<6422528xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_3(%x: memref<6422528xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<6422528xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<6422528xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<6422528xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_1(%x: memref<6422528xf32>, %out: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c28 = arith.constant 28 : index
    %c56 = arith.constant 56 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c256 : index
      %pix = arith.divui %i, %c256 : index
      %ox = arith.remui %pix, %c28 : index
      %r1 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %b_h = arith.muli %b, %c56 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c56 : index
      %cy_0 = arith.remui %py_0, %c56 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c56 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c56 : index
      %cx_0_0 = arith.remui %px_0_0, %c56 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c256 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<6422528xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c56 : index
      %cx_0_1 = arith.remui %px_0_1, %c56 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c256 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<6422528xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c56 : index
      %cy_1 = arith.remui %py_1, %c56 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c56 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c56 : index
      %cx_1_0 = arith.remui %px_1_0, %c56 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c256 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<6422528xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_1 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_1 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c56 : index
      %cx_1_1 = arith.remui %px_1_1, %c56 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c256 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<6422528xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      memref.store %m_1_1, %out[%i] : memref<1605632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<1605632xf32>, %dst: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 784 : index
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
      %v = memref.load %src[%s_idx] : memref<1605632xf32>
      memref.store %v, %dst[%i] : memref<1605632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @reduce(%input: memref<1605632xf32>, %output: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 16 : index
    %lanes = arith.constant 49 : index
    %sk = arith.constant 16 : index
    %k784 = arith.constant 784 : index
    %k1 = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_t0 = arith.muli %outer, %k784 : index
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
          %loaded = memref.load %input[%address] : memref<1605632xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %total, %output[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_0(%input: memref<32768xf32>, %output: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 2048 : index
    %lanes = arith.constant 16 : index
    %sk = arith.constant 1 : index
    %k16 = arith.constant 16 : index
    %k0 = arith.constant 0 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x44440000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k16 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<32768xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %quotient = arith.divf %total, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %quotient, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials(%a: memref<2048xf32>, %b: memref<2560xf32>, %c: memref<160xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 10 : index
    %pb = arith.constant 256 : index
    %rb = arith.constant 8 : index
    %sb = arith.constant 128 : index
    %sa = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<2048xf32>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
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
        memref.store %dot, %c[%c_index] : memref<160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<160xf32>, %out: memref<80xf32>, %bias: memref<10xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 10 : index
    %slice_pitch = arith.constant 80 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<160xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<10xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<80xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
