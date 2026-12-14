module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s16: memref<154140672xf32>, %s0: memref<34848xf32>, %s1: memref<96xf32>, %s18: memref<71663616xf32>, %s2: memref<614400xf32>, %s3: memref<256xf32>, %ws_conv_nhwc_col_398721024_s6: memref<398721024xf32>, %s4: memref<884736xf32>, %ws_conv_nhwc_krsc_884736_s6: memref<884736xf32>, %s5: memref<384xf32>, %ws_conv_nhwc_col_598081536_s8: memref<598081536xf32>, %s6: memref<1327104xf32>, %ws_conv_nhwc_krsc_1327104_s8: memref<1327104xf32>, %s7: memref<384xf32>, %ws_conv_nhwc_col_598081536_s10: memref<598081536xf32>, %s8: memref<884736xf32>, %ws_conv_nhwc_krsc_884736_s10: memref<884736xf32>, %s9: memref<256xf32>, %ws_nchw_s26_v2: memref<9437184xf32>, %s10: memref<37748736xf32>, %s28: memref<4194304xf32>, %s11: memref<4096xf32>, %s12: memref<16777216xf32>, %s29: memref<4194304xf32>, %s13: memref<4096xf32>, %s14: memref<4096000xf32>, %s30: memref<1024000xf32>, %s15: memref<1000xf32>) {
    %c98304 = arith.constant 98304 : index
    %c297369600 = arith.constant 297369600 : index
    %c262144 = arith.constant 262144 : index
    %c191102976 = arith.constant 191102976 : index
    %c173056 = arith.constant 173056 : index
    %c58982400 = arith.constant 58982400 : index
    %c519168 = arith.constant 519168 : index
    %c884736 = arith.constant 884736 : index
    %c384 = arith.constant 384 : index
    %c2304 = arith.constant 2304 : index
    %c88473600 = arith.constant 88473600 : index
    %c1327104 = arith.constant 1327104 : index
    %c3456 = arith.constant 3456 : index
    %c256 = arith.constant 256 : index
    %c9437184 = arith.constant 9437184 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c4608 = arith.constant 4608 : index
    %c1024 = arith.constant 1024 : index
    %c1000 = arith.constant 1000 : index
    %s17 = memref.alloc() : memref<297369600xf32>
    %s20 = memref.alloc() : memref<191102976xf32>
    %s21 = memref.alloc() : memref<44302336xf32>
    %ws_nhwc_s21_v1 = memref.alloc() : memref<44302336xf32>
    %ws_conv_nhwc_pad_58982400_s6 = memref.alloc() : memref<58982400xf32>
    %s23 = memref.alloc() : memref<66453504xf32>
    %ws_conv_nhwc_pad_88473600_s8 = memref.alloc() : memref<88473600xf32>
    %s24 = memref.alloc() : memref<66453504xf32>
    %ws_conv_nhwc_pad_88473600_s10 = memref.alloc() : memref<88473600xf32>
    %s25 = memref.alloc() : memref<44302336xf32>
    %s26 = memref.alloc() : memref<9437184xf32>
    %ws_s28_8388608_s13 = memref.alloc() : memref<8388608xf32>
    %ws_s29_8388608_s15 = memref.alloc() : memref<8388608xf32>
    %ws_s30_4096000_s17 = memref.alloc() : memref<4096000xf32>
    func.call @conv2d(%s16, %s0, %s17, %c98304) {kcert.stage = "s0_nchw_conv_0"} : (memref<154140672xf32>, memref<34848xf32>, memref<297369600xf32>, index) -> ()
    func.call @conv_epilogue(%s17, %s1, %c297369600) {kcert.stage = "s0_nchw_conv_1"} : (memref<297369600xf32>, memref<96xf32>, index) -> ()
    func.call @pool(%s17, %s18, %c98304) {kcert.stage = "s2_archived_pool"} : (memref<297369600xf32>, memref<71663616xf32>, index) -> ()
    func.call @conv2d_0(%s18, %s2, %s20, %c262144) {kcert.stage = "s3_nchw_conv_0"} : (memref<71663616xf32>, memref<614400xf32>, memref<191102976xf32>, index) -> ()
    func.call @conv_epilogue_0(%s20, %s3, %c191102976) {kcert.stage = "s3_nchw_conv_1"} : (memref<191102976xf32>, memref<256xf32>, index) -> ()
    func.call @pool_0(%s20, %s21, %c262144) {kcert.stage = "s5_archived_pool"} : (memref<191102976xf32>, memref<44302336xf32>, index) -> ()
    func.call @to_nhwc(%s21, %ws_nhwc_s21_v1, %c173056) {kcert.stage = "s6_nhwc_conv_0"} : (memref<44302336xf32>, memref<44302336xf32>, index) -> ()
    func.call @conv_nhwc_pad(%ws_nhwc_s21_v1, %ws_conv_nhwc_pad_58982400_s6, %c58982400) {kcert.stage = "s6_nhwc_conv_1"} : (memref<44302336xf32>, memref<58982400xf32>, index) -> ()
    func.call @conv_nhwc_im2col(%ws_conv_nhwc_pad_58982400_s6, %ws_conv_nhwc_col_398721024_s6, %c519168) {kcert.stage = "s6_nhwc_conv_2"} : (memref<58982400xf32>, memref<398721024xf32>, index) -> ()
    func.call @conv_krsc(%s4, %ws_conv_nhwc_krsc_884736_s6, %c884736) {kcert.stage = "s6_nhwc_conv_3"} : (memref<884736xf32>, memref<884736xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_conv_nhwc_col_398721024_s6, %ws_conv_nhwc_krsc_884736_s6, %s23, %s5, %c173056, %c384, %c2304) {kcert.stage = "s6_nhwc_conv_4"} : (memref<398721024xf32>, memref<884736xf32>, memref<66453504xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @conv_nhwc_pad_0(%s23, %ws_conv_nhwc_pad_88473600_s8, %c88473600) {kcert.stage = "s8_nhwc_conv_0"} : (memref<66453504xf32>, memref<88473600xf32>, index) -> ()
    func.call @conv_nhwc_im2col_0(%ws_conv_nhwc_pad_88473600_s8, %ws_conv_nhwc_col_598081536_s8, %c519168) {kcert.stage = "s8_nhwc_conv_1"} : (memref<88473600xf32>, memref<598081536xf32>, index) -> ()
    func.call @conv_krsc_0(%s6, %ws_conv_nhwc_krsc_1327104_s8, %c1327104) {kcert.stage = "s8_nhwc_conv_2"} : (memref<1327104xf32>, memref<1327104xf32>, index) -> ()
    func.call @conv_nhwc_gemm_0(%ws_conv_nhwc_col_598081536_s8, %ws_conv_nhwc_krsc_1327104_s8, %s24, %s7, %c173056, %c384, %c3456) {kcert.stage = "s8_nhwc_conv_3"} : (memref<598081536xf32>, memref<1327104xf32>, memref<66453504xf32>, memref<384xf32>, index, index, index) -> ()
    func.call @conv_nhwc_pad_0(%s24, %ws_conv_nhwc_pad_88473600_s10, %c88473600) {kcert.stage = "s10_nhwc_conv_0"} : (memref<66453504xf32>, memref<88473600xf32>, index) -> ()
    func.call @conv_nhwc_im2col_0(%ws_conv_nhwc_pad_88473600_s10, %ws_conv_nhwc_col_598081536_s10, %c519168) {kcert.stage = "s10_nhwc_conv_1"} : (memref<88473600xf32>, memref<598081536xf32>, index) -> ()
    func.call @conv_krsc_1(%s8, %ws_conv_nhwc_krsc_884736_s10, %c884736) {kcert.stage = "s10_nhwc_conv_2"} : (memref<884736xf32>, memref<884736xf32>, index) -> ()
    func.call @conv_nhwc_gemm_1(%ws_conv_nhwc_col_598081536_s10, %ws_conv_nhwc_krsc_884736_s10, %s25, %s9, %c173056, %c256, %c3456) {kcert.stage = "s10_nhwc_conv_3"} : (memref<598081536xf32>, memref<884736xf32>, memref<44302336xf32>, memref<256xf32>, index, index, index) -> ()
    func.call @nhwc_max_pool(%s25, %s26, %c9437184) {kcert.stage = "s12_nhwc_max_pool"} : (memref<44302336xf32>, memref<9437184xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s26, %ws_nchw_s26_v2, %c9437184) {kcert.stage = "s13_archived_gemm_splitk_0"} : (memref<9437184xf32>, memref<9437184xf32>, index) -> ()
    func.call @split_partials(%ws_nchw_s26_v2, %s10, %ws_s28_8388608_s13, %c2048, %c4096, %c4608) {kcert.stage = "s13_archived_gemm_splitk_1"} : (memref<9437184xf32>, memref<37748736xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s28_8388608_s13, %s28, %s11, %c1024) {kcert.stage = "s13_archived_gemm_splitk_2"} : (memref<8388608xf32>, memref<4194304xf32>, memref<4096xf32>, index) -> ()
    func.call @split_partials_0(%s28, %s12, %ws_s29_8388608_s15, %c2048, %c4096, %c2048) {kcert.stage = "s15_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<16777216xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s29_8388608_s15, %s29, %s13, %c1024) {kcert.stage = "s15_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<4194304xf32>, memref<4096xf32>, index) -> ()
    func.call @split_partials_1(%s29, %s14, %ws_s30_4096000_s17, %c4096, %c1000, %c1024) {kcert.stage = "s17_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<4096000xf32>, memref<4096000xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s30_4096000_s17, %s30, %s15, %c1024) {kcert.stage = "s17_archived_gemm_splitk_1"} : (memref<4096000xf32>, memref<1024000xf32>, memref<1000xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<154140672xf32>, %weight: memref<34848xf32>, %output: memref<297369600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 3025 : index
    %terms = arith.constant 363 : index
    %taps = arith.constant 121 : index
    %kernel_w = arith.constant 11 : index
    %out_w = arith.constant 55 : index
    %stride_h = arith.constant 224 : index
    %step_h = arith.constant 4 : index
    %step_w = arith.constant 4 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 225 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 222 : index
    %pad_w = arith.constant 2 : index
    %limit_w = arith.constant 225 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 222 : index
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
          %padded_h = arith.addi %scaled_h, %kh : index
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
          %x = memref.load %input[%address] : memref<154140672xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<34848xf32>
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

  func.func @conv2d_0(%input: memref<71663616xf32>, %weight: memref<614400xf32>, %output: memref<191102976xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 729 : index
    %batch_stride = arith.constant 69984 : index
    %out_length = arith.constant 729 : index
    %terms = arith.constant 2400 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 27 : index
    %stride_h = arith.constant 27 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 28 : index
    %extent_h = arith.constant 27 : index
    %shift_h = arith.constant 25 : index
    %pad_w = arith.constant 2 : index
    %limit_w = arith.constant 28 : index
    %extent_w = arith.constant 27 : index
    %shift_w = arith.constant 25 : index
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
          %x = memref.load %input[%address] : memref<71663616xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<614400xf32>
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
        memref.store %sum, %output[%out_index] : memref<191102976xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_0(%output: memref<191102976xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c729 = arith.constant 729 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<191102976xf32>
      %plane = arith.divui %i, %c729 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<191102976xf32>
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

  func.func @to_nhwc(%input: memref<44302336xf32>, %nhwc: memref<44302336xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 169 : index
    %bstride = arith.constant 43264 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 256 : index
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
          %x = memref.load %input[%addr] : memref<44302336xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<44302336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_pad(%x: memref<44302336xf32>, %out: memref<58982400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c15 = arith.constant 15 : index
    %c1024 = arith.constant 1024 : index
    %c1 = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c12 = arith.constant 12 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c256 : index
      %r0 = arith.divui %j, %c256 : index
      %px = arith.remui %r0, %c15 : index
      %r1 = arith.divui %r0, %c15 : index
      %py = arith.remui %r1, %c15 : index
      %r2 = arith.divui %r1, %c15 : index
      %n = arith.remui %r2, %c1024 : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c14 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c12 : index
      %cy = arith.remui %sy, %c13 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c14 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c12 : index
      %cx = arith.remui %sx, %c13 : index
      %inside = arith.andi %iny, %inx : i1
      %nh = arith.muli %n, %c13 : index
      %ny = arith.addi %nh, %cy : index
      %yw = arith.muli %ny, %c13 : index
      %yx = arith.addi %yw, %cx : index
      %yc = arith.muli %yx, %c256 : index
      %address = arith.addi %yc, %c : index
      %xl = memref.load %x[%address] : memref<44302336xf32>
      %xs = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xs, %out[%i] : memref<58982400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col(%x: memref<58982400xf32>, %col: memref<398721024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c13 = arith.constant 13 : index
    %c1024 = arith.constant 1024 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c256 = arith.constant 256 : index
    %c768 = arith.constant 768 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c3 : index
      %pix = arith.divui %j, %c3 : index
      %ox = arith.remui %pix, %c13 : index
      %r2 = arith.divui %pix, %c13 : index
      %oy = arith.remui %r2, %c13 : index
      %r3 = arith.divui %r2, %c13 : index
      %n = arith.remui %r3, %c1024 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c1 : index
      %nh = arith.muli %n, %c15 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c15 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c256 : index
      %obase = arith.muli %r, %c768 : index
      scf.for %c = %zero to %c768 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<58982400xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<398721024xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_krsc(%w: memref<884736xf32>, %out: memref<884736xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c256 : index
      %r = arith.divui %j, %c256 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c256 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<884736xf32>
      memref.store %wl, %out[%i] : memref<884736xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm(%a: memref<398721024xf32>, %b: memref<884736xf32>, %c: memref<66453504xf32>, %bias: memref<384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 2304 : index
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
          %av = memref.load %a[%a_index] : memref<398721024xf32>
          %bv = memref.load %b[%b_index] : memref<884736xf32>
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
        %e_b = memref.load %bias[%column] : memref<384xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<66453504xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_pad_0(%x: memref<66453504xf32>, %out: memref<88473600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c15 = arith.constant 15 : index
    %c1024 = arith.constant 1024 : index
    %c1 = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c12 = arith.constant 12 : index
    %c13 = arith.constant 13 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c384 : index
      %r0 = arith.divui %j, %c384 : index
      %px = arith.remui %r0, %c15 : index
      %r1 = arith.divui %r0, %c15 : index
      %py = arith.remui %r1, %c15 : index
      %r2 = arith.divui %r1, %c15 : index
      %n = arith.remui %r2, %c1024 : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c14 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c12 : index
      %cy = arith.remui %sy, %c13 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c14 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c12 : index
      %cx = arith.remui %sx, %c13 : index
      %inside = arith.andi %iny, %inx : i1
      %nh = arith.muli %n, %c13 : index
      %ny = arith.addi %nh, %cy : index
      %yw = arith.muli %ny, %c13 : index
      %yx = arith.addi %yw, %cx : index
      %yc = arith.muli %yx, %c384 : index
      %address = arith.addi %yc, %c : index
      %xl = memref.load %x[%address] : memref<66453504xf32>
      %xs = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xs, %out[%i] : memref<88473600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col_0(%x: memref<88473600xf32>, %col: memref<598081536xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c13 = arith.constant 13 : index
    %c1024 = arith.constant 1024 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c384 = arith.constant 384 : index
    %c1152 = arith.constant 1152 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c3 : index
      %pix = arith.divui %j, %c3 : index
      %ox = arith.remui %pix, %c13 : index
      %r2 = arith.divui %pix, %c13 : index
      %oy = arith.remui %r2, %c13 : index
      %r3 = arith.divui %r2, %c13 : index
      %n = arith.remui %r3, %c1024 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c1 : index
      %nh = arith.muli %n, %c15 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c15 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c384 : index
      %obase = arith.muli %r, %c1152 : index
      scf.for %c = %zero to %c1152 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<88473600xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<598081536xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_krsc_0(%w: memref<1327104xf32>, %out: memref<1327104xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c384 : index
      %r = arith.divui %j, %c384 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c384 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<1327104xf32>
      memref.store %wl, %out[%i] : memref<1327104xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_0(%a: memref<598081536xf32>, %b: memref<1327104xf32>, %c: memref<66453504xf32>, %bias: memref<384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3456 : index
    %n = arith.constant 384 : index
    %pb = arith.constant 3456 : index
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
          %av = memref.load %a[%a_index] : memref<598081536xf32>
          %bv = memref.load %b[%b_index] : memref<1327104xf32>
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
        %e_b = memref.load %bias[%column] : memref<384xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<66453504xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_krsc_1(%w: memref<884736xf32>, %out: memref<884736xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c384 = arith.constant 384 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c384 : index
      %r = arith.divui %j, %c384 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c384 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<884736xf32>
      memref.store %wl, %out[%i] : memref<884736xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_gemm_1(%a: memref<598081536xf32>, %b: memref<884736xf32>, %c: memref<44302336xf32>, %bias: memref<256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3456 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 3456 : index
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
          %av = memref.load %a[%a_index] : memref<598081536xf32>
          %bv = memref.load %b[%b_index] : memref<884736xf32>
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
        memref.store %e_r0, %c[%c_index] : memref<44302336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_max_pool(%x: memref<44302336xf32>, %out: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c6 = arith.constant 6 : index
    %c13 = arith.constant 13 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %ch = arith.remui %j, %c256 : index
      %pix = arith.divui %j, %c256 : index
      %ox = arith.remui %pix, %c6 : index
      %r1 = arith.divui %pix, %c6 : index
      %oy = arith.remui %r1, %c6 : index
      %b = arith.divui %r1, %c6 : index
      %b_h = arith.muli %b, %c13 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c13 : index
      %cy_0 = arith.remui %py_0, %c13 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c13 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c13 : index
      %cx_0_0 = arith.remui %px_0_0, %c13 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c256 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<44302336xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c13 : index
      %cx_0_1 = arith.remui %px_0_1, %c13 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c256 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<44302336xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %inx_0_2 = arith.cmpi ult, %px_0_2, %c13 : index
      %cx_0_2 = arith.remui %px_0_2, %c13 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c256 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<44302336xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c13 : index
      %cy_1 = arith.remui %py_1, %c13 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c13 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c13 : index
      %cx_1_0 = arith.remui %px_1_0, %c13 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c256 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<44302336xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c13 : index
      %cx_1_1 = arith.remui %px_1_1, %c13 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c256 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<44302336xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %inx_1_2 = arith.cmpi ult, %px_1_2, %c13 : index
      %cx_1_2 = arith.remui %px_1_2, %c13 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c256 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<44302336xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %iny_2 = arith.cmpi ult, %py_2, %c13 : index
      %cy_2 = arith.remui %py_2, %c13 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c13 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %inx_2_0 = arith.cmpi ult, %px_2_0, %c13 : index
      %cx_2_0 = arith.remui %px_2_0, %c13 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c256 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<44302336xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %inx_2_1 = arith.cmpi ult, %px_2_1, %c13 : index
      %cx_2_1 = arith.remui %px_2_1, %c13 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c256 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<44302336xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %inx_2_2 = arith.cmpi ult, %px_2_2, %c13 : index
      %cx_2_2 = arith.remui %px_2_2, %c13 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c256 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<44302336xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<9437184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<9437184xf32>, %dst: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 36 : index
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
      %v = memref.load %src[%s_idx] : memref<9437184xf32>
      memref.store %v, %dst[%i] : memref<9437184xf32>
    } {kcert.id = "elem"}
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
          %av = memref.load %a[%a_index] : memref<9437184xf32>
          %bv = memref.load %b[%b_index] : memref<37748736xf32>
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<16777216xf32>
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
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_1(%a: memref<4194304xf32>, %b: memref<4096000xf32>, %c: memref<4096000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 4096 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 1024 : index
    %sa = arith.constant 1024 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<4096000xf32>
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
        memref.store %dot, %c[%c_index] : memref<4096000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_0(%w: memref<4096000xf32>, %out: memref<1024000xf32>, %bias: memref<1000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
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
          %x = memref.load %w[%index] : memref<4096000xf32>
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
