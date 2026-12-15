module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s16: memref<154140672xf32>, %s0: memref<34848xf32>, %s1: memref<96xf32>, %s2: memref<614400xf32>, %s3: memref<256xf32>, %s4: memref<884736xf32>, %s5: memref<384xf32>, %s6: memref<1327104xf32>, %s7: memref<384xf32>, %s8: memref<884736xf32>, %s9: memref<256xf32>, %ws_nchw_s26_v2: memref<9437184xf32>, %s10: memref<37748736xf32>, %s11: memref<4096xf32>, %s28: memref<4194304xf32>, %s12: memref<16777216xf32>, %s13: memref<4096xf32>, %s29: memref<4194304xf32>, %s14: memref<4096000xf32>, %s30: memref<1024000xf32>, %s15: memref<1000xf32>) {
    %c159694848 = arith.constant 159694848 : index
    %c41472 = arith.constant 41472 : index
    %c98304 = arith.constant 98304 : index
    %c297369600 = arith.constant 297369600 : index
    %c746496 = arith.constant 746496 : index
    %c262144 = arith.constant 262144 : index
    %c191102976 = arith.constant 191102976 : index
    %c44302336 = arith.constant 44302336 : index
    %c393216 = arith.constant 393216 : index
    %c66453504 = arith.constant 66453504 : index
    %c9437184 = arith.constant 9437184 : index
    %c1024 = arith.constant 1024 : index
    %c4096 = arith.constant 4096 : index
    %c9216 = arith.constant 9216 : index
    %c4194304 = arith.constant 4194304 : index
    %c1000 = arith.constant 1000 : index
    %ws_conv_s2d_x_159694848_s0 = memref.alloc() : memref<159694848xf32>
    %ws_conv_s2d_w_41472_s0 = memref.alloc() : memref<41472xf32>
    %s17 = memref.alloc() : memref<297369600xf32>
    %s18 = memref.alloc() : memref<71663616xf32>
    %ws_nhwc_s18_v1 = memref.alloc() : memref<71663616xf32>
    %ws_conv_nhwc_krsc_614400_s3 = memref.alloc() : memref<614400xf32>
    %ws_conv_nhwc_prebias_191102976_s3 = memref.alloc() : memref<191102976xf32>
    %s20 = memref.alloc() : memref<191102976xf32>
    %s21 = memref.alloc() : memref<44302336xf32>
    %ws_conv_nhwc_krsc_884736_s6 = memref.alloc() : memref<884736xf32>
    %ws_conv_nhwc_prebias_66453504_s6 = memref.alloc() : memref<66453504xf32>
    %s23 = memref.alloc() : memref<66453504xf32>
    %ws_conv_nhwc_krsc_1327104_s8 = memref.alloc() : memref<1327104xf32>
    %ws_conv_nhwc_prebias_66453504_s8 = memref.alloc() : memref<66453504xf32>
    %s24 = memref.alloc() : memref<66453504xf32>
    %ws_conv_nhwc_krsc_884736_s10 = memref.alloc() : memref<884736xf32>
    %ws_conv_nhwc_prebias_44302336_s10 = memref.alloc() : memref<44302336xf32>
    %s25 = memref.alloc() : memref<44302336xf32>
    %s26 = memref.alloc() : memref<9437184xf32>
    %ws_direct_rne_out_4194304_s13 = memref.alloc() : memref<4194304xf32>
    %ws_direct_rne_out_4194304_s15 = memref.alloc() : memref<4194304xf32>
    %ws_s30_4096000_s17 = memref.alloc() : memref<4096000xf32>
    func.call @conv_s2d_input(%s16, %ws_conv_s2d_x_159694848_s0, %c159694848) {kcert.stage = "s0_archived_conv_s2d_0"} : (memref<154140672xf32>, memref<159694848xf32>, index) -> ()
    func.call @conv_s2d_weight(%s0, %ws_conv_s2d_w_41472_s0, %c41472) {kcert.stage = "s0_archived_conv_s2d_1"} : (memref<34848xf32>, memref<41472xf32>, index) -> ()
    func.call @conv2d(%ws_conv_s2d_x_159694848_s0, %ws_conv_s2d_w_41472_s0, %s17, %c98304) {kcert.stage = "s0_archived_conv_s2d_2"} : (memref<159694848xf32>, memref<41472xf32>, memref<297369600xf32>, index) -> ()
    func.call @conv_epilogue(%s17, %s1, %c297369600) {kcert.stage = "s0_archived_conv_s2d_3"} : (memref<297369600xf32>, memref<96xf32>, index) -> ()
    func.call @pool(%s17, %s18, %c98304) {kcert.stage = "s2_archived_pool"} : (memref<297369600xf32>, memref<71663616xf32>, index) -> ()
    func.call @to_nhwc(%s18, %ws_nhwc_s18_v1, %c746496) {kcert.stage = "s3_nhwc_conv_wgmma_0"} : (memref<71663616xf32>, memref<71663616xf32>, index) -> ()
    func.call @to_krsc(%s2, %ws_conv_nhwc_krsc_614400_s3) {kcert.stage = "s3_nhwc_conv_wgmma_1"} : (memref<614400xf32>, memref<614400xf32>) -> ()
    func.call @conv2d_0(%ws_nhwc_s18_v1, %ws_conv_nhwc_krsc_614400_s3, %ws_conv_nhwc_prebias_191102976_s3, %c262144) {kcert.stage = "s3_nhwc_conv_wgmma_2"} : (memref<71663616xf32>, memref<614400xf32>, memref<191102976xf32>, index) -> ()
    func.call @nhwc_bias_tail(%ws_conv_nhwc_prebias_191102976_s3, %s3, %s20, %c191102976) {kcert.stage = "s3_nhwc_conv_wgmma_3"} : (memref<191102976xf32>, memref<256xf32>, memref<191102976xf32>, index) -> ()
    func.call @nhwc_max_pool(%s20, %s21, %c44302336) {kcert.stage = "s5_nhwc_max_pool"} : (memref<191102976xf32>, memref<44302336xf32>, index) -> ()
    func.call @to_krsc_0(%s4, %ws_conv_nhwc_krsc_884736_s6) {kcert.stage = "s6_nhwc_conv_wgmma_0"} : (memref<884736xf32>, memref<884736xf32>) -> ()
    func.call @conv2d_1(%s21, %ws_conv_nhwc_krsc_884736_s6, %ws_conv_nhwc_prebias_66453504_s6, %c393216) {kcert.stage = "s6_nhwc_conv_wgmma_1"} : (memref<44302336xf32>, memref<884736xf32>, memref<66453504xf32>, index) -> ()
    func.call @nhwc_bias_tail_0(%ws_conv_nhwc_prebias_66453504_s6, %s5, %s23, %c66453504) {kcert.stage = "s6_nhwc_conv_wgmma_2"} : (memref<66453504xf32>, memref<384xf32>, memref<66453504xf32>, index) -> ()
    func.call @to_krsc_1(%s6, %ws_conv_nhwc_krsc_1327104_s8) {kcert.stage = "s8_nhwc_conv_wgmma_0"} : (memref<1327104xf32>, memref<1327104xf32>) -> ()
    func.call @conv2d_2(%s23, %ws_conv_nhwc_krsc_1327104_s8, %ws_conv_nhwc_prebias_66453504_s8, %c393216) {kcert.stage = "s8_nhwc_conv_wgmma_1"} : (memref<66453504xf32>, memref<1327104xf32>, memref<66453504xf32>, index) -> ()
    func.call @nhwc_bias_tail_0(%ws_conv_nhwc_prebias_66453504_s8, %s7, %s24, %c66453504) {kcert.stage = "s8_nhwc_conv_wgmma_2"} : (memref<66453504xf32>, memref<384xf32>, memref<66453504xf32>, index) -> ()
    func.call @to_krsc_2(%s8, %ws_conv_nhwc_krsc_884736_s10) {kcert.stage = "s10_nhwc_conv_wgmma_0"} : (memref<884736xf32>, memref<884736xf32>) -> ()
    func.call @conv2d_3(%s24, %ws_conv_nhwc_krsc_884736_s10, %ws_conv_nhwc_prebias_44302336_s10, %c262144) {kcert.stage = "s10_nhwc_conv_wgmma_1"} : (memref<66453504xf32>, memref<884736xf32>, memref<44302336xf32>, index) -> ()
    func.call @nhwc_bias_tail_1(%ws_conv_nhwc_prebias_44302336_s10, %s9, %s25, %c44302336) {kcert.stage = "s10_nhwc_conv_wgmma_2"} : (memref<44302336xf32>, memref<256xf32>, memref<44302336xf32>, index) -> ()
    func.call @nhwc_max_pool_0(%s25, %s26, %c9437184) {kcert.stage = "s12_nhwc_max_pool"} : (memref<44302336xf32>, memref<9437184xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s26, %ws_nchw_s26_v2, %c9437184) {kcert.stage = "s13_addmm_0"} : (memref<9437184xf32>, memref<9437184xf32>, index) -> ()
    func.call @direct_rne_gemm(%ws_nchw_s26_v2, %s10, %ws_direct_rne_out_4194304_s13, %c1024, %c4096, %c9216) {kcert.stage = "s13_addmm_1"} : (memref<9437184xf32>, memref<37748736xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @nhwc_bias_tail_2(%ws_direct_rne_out_4194304_s13, %s11, %s28, %c4194304) {kcert.stage = "s13_addmm_2"} : (memref<4194304xf32>, memref<4096xf32>, memref<4194304xf32>, index) -> ()
    func.call @tensor_op(%s28, %c4194304) {kcert.stage = "s14_relu"} : (memref<4194304xf32>, index) -> ()
    func.call @direct_rne_gemm_0(%s28, %s12, %ws_direct_rne_out_4194304_s15, %c1024, %c4096, %c4096) {kcert.stage = "s15_addmm_0"} : (memref<4194304xf32>, memref<16777216xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @nhwc_bias_tail_2(%ws_direct_rne_out_4194304_s15, %s13, %s29, %c4194304) {kcert.stage = "s15_addmm_1"} : (memref<4194304xf32>, memref<4096xf32>, memref<4194304xf32>, index) -> ()
    func.call @tensor_op(%s29, %c4194304) {kcert.stage = "s16_relu"} : (memref<4194304xf32>, index) -> ()
    func.call @split_partials(%s29, %s14, %ws_s30_4096000_s17, %c4096, %c1000, %c1024) {kcert.stage = "s17_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<4096000xf32>, memref<4096000xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s30_4096000_s17, %s30, %s15, %c1024) {kcert.stage = "s17_archived_gemm_splitk_1"} : (memref<4096000xf32>, memref<1024000xf32>, memref<1000xf32>, index) -> ()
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

  func.func @to_nhwc(%input: memref<71663616xf32>, %nhwc: memref<71663616xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 729 : index
    %bstride = arith.constant 69984 : index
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
          %x = memref.load %input[%addr] : memref<71663616xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<71663616xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc(%weight: memref<614400xf32>, %krsc: memref<614400xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 614400 : index
    %channels = arith.constant 96 : index
    %taps = arith.constant 25 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<614400xf32>
      memref.store %w, %krsc[%i] : memref<614400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<71663616xf32>, %weight: memref<614400xf32>, %output: memref<191102976xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 69984 : index
    %batch_stride = arith.constant 69984 : index
    %out_length = arith.constant 729 : index
    %terms = arith.constant 2400 : index
    %taps = arith.constant 2400 : index
    %kernel_w = arith.constant 480 : index
    %out_w = arith.constant 27 : index
    %stride_h = arith.constant 2592 : index
    %step_w = arith.constant 96 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 28 : index
    %extent_h = arith.constant 27 : index
    %shift_h = arith.constant 25 : index
    %pad_w = arith.constant 192 : index
    %limit_w = arith.constant 2783 : index
    %extent_w = arith.constant 2592 : index
    %shift_w = arith.constant 2400 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 191102976 : index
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
          memref.store %stored, %output[%store_address] : memref<191102976xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail(%src: memref<191102976xf32>, %bias: memref<256xf32>, %dst: memref<191102976xf32>, %count: index) {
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
      %x = memref.load %src[%i] : memref<191102976xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      %pos = arith.cmpf ogt, %v0, %zf : f32
      %v1 = arith.select %pos, %v0, %zf : f32
      memref.store %v1, %dst[%i] : memref<191102976xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool(%x: memref<191102976xf32>, %out: memref<44302336xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c13 = arith.constant 13 : index
    %c27 = arith.constant 27 : index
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
      %ox = arith.remui %pix, %c13 : index
      %r1 = arith.divui %pix, %c13 : index
      %oy = arith.remui %r1, %c13 : index
      %b = arith.divui %r1, %c13 : index
      %b_h = arith.muli %b, %c27 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %iny_0 = arith.cmpi ult, %py_0, %c27 : index
      %cy_0 = arith.remui %py_0, %c27 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c27 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %inx_0_0 = arith.cmpi ult, %px_0_0, %c27 : index
      %cx_0_0 = arith.remui %px_0_0, %c27 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c256 : index
      %pb_0_0 = arith.addi %pc_0_0, %cbase : index
      %addr_0_0 = arith.addi %pb_0_0, %l4 : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<191102976xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c27 : index
      %cx_0_1 = arith.remui %px_0_1, %c27 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c256 : index
      %pb_0_1 = arith.addi %pc_0_1, %cbase : index
      %addr_0_1 = arith.addi %pb_0_1, %l4 : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<191102976xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %inx_0_2 = arith.cmpi ult, %px_0_2, %c27 : index
      %cx_0_2 = arith.remui %px_0_2, %c27 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c256 : index
      %pb_0_2 = arith.addi %pc_0_2, %cbase : index
      %addr_0_2 = arith.addi %pb_0_2, %l4 : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<191102976xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %iny_1 = arith.cmpi ult, %py_1, %c27 : index
      %cy_1 = arith.remui %py_1, %c27 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c27 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %inx_1_0 = arith.cmpi ult, %px_1_0, %c27 : index
      %cx_1_0 = arith.remui %px_1_0, %c27 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c256 : index
      %pb_1_0 = arith.addi %pc_1_0, %cbase : index
      %addr_1_0 = arith.addi %pb_1_0, %l4 : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<191102976xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %inx_1_1 = arith.cmpi ult, %px_1_1, %c27 : index
      %cx_1_1 = arith.remui %px_1_1, %c27 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c256 : index
      %pb_1_1 = arith.addi %pc_1_1, %cbase : index
      %addr_1_1 = arith.addi %pb_1_1, %l4 : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<191102976xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %inx_1_2 = arith.cmpi ult, %px_1_2, %c27 : index
      %cx_1_2 = arith.remui %px_1_2, %c27 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c256 : index
      %pb_1_2 = arith.addi %pc_1_2, %cbase : index
      %addr_1_2 = arith.addi %pb_1_2, %l4 : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<191102976xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %iny_2 = arith.cmpi ult, %py_2, %c27 : index
      %cy_2 = arith.remui %py_2, %c27 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c27 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %inx_2_0 = arith.cmpi ult, %px_2_0, %c27 : index
      %cx_2_0 = arith.remui %px_2_0, %c27 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c256 : index
      %pb_2_0 = arith.addi %pc_2_0, %cbase : index
      %addr_2_0 = arith.addi %pb_2_0, %l4 : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<191102976xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %inx_2_1 = arith.cmpi ult, %px_2_1, %c27 : index
      %cx_2_1 = arith.remui %px_2_1, %c27 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c256 : index
      %pb_2_1 = arith.addi %pc_2_1, %cbase : index
      %addr_2_1 = arith.addi %pb_2_1, %l4 : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<191102976xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %inx_2_2 = arith.cmpi ult, %px_2_2, %c27 : index
      %cx_2_2 = arith.remui %px_2_2, %c27 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c256 : index
      %pb_2_2 = arith.addi %pc_2_2, %cbase : index
      %addr_2_2 = arith.addi %pb_2_2, %l4 : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<191102976xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<44302336xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_0(%weight: memref<884736xf32>, %krsc: memref<884736xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 884736 : index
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
      %w = memref.load %weight[%index] : memref<884736xf32>
      memref.store %w, %krsc[%i] : memref<884736xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<44302336xf32>, %weight: memref<884736xf32>, %output: memref<66453504xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 43264 : index
    %batch_stride = arith.constant 43264 : index
    %out_length = arith.constant 169 : index
    %terms = arith.constant 2304 : index
    %taps = arith.constant 2304 : index
    %kernel_w = arith.constant 768 : index
    %out_w = arith.constant 13 : index
    %stride_h = arith.constant 3328 : index
    %step_w = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 13 : index
    %extent_h = arith.constant 13 : index
    %shift_h = arith.constant 12 : index
    %pad_w = arith.constant 256 : index
    %limit_w = arith.constant 3583 : index
    %extent_w = arith.constant 3328 : index
    %shift_w = arith.constant 3072 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 66453504 : index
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
          %x = memref.load %input[%address] : memref<44302336xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<884736xf32>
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
          memref.store %stored, %output[%store_address] : memref<66453504xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_0(%src: memref<66453504xf32>, %bias: memref<384xf32>, %dst: memref<66453504xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %cOC4 = arith.constant 96 : index
    %zf = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %cOC4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %x = memref.load %src[%i] : memref<66453504xf32>
      %b = memref.load %bias[%c] : memref<384xf32>
      %v0 = arith.addf %x, %b : f32
      %pos = arith.cmpf ogt, %v0, %zf : f32
      %v1 = arith.select %pos, %v0, %zf : f32
      memref.store %v1, %dst[%i] : memref<66453504xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_1(%weight: memref<1327104xf32>, %krsc: memref<1327104xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 1327104 : index
    %channels = arith.constant 384 : index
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
      %w = memref.load %weight[%index] : memref<1327104xf32>
      memref.store %w, %krsc[%i] : memref<1327104xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<66453504xf32>, %weight: memref<1327104xf32>, %output: memref<66453504xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 384 : index
    %plane = arith.constant 64896 : index
    %batch_stride = arith.constant 64896 : index
    %out_length = arith.constant 169 : index
    %terms = arith.constant 3456 : index
    %taps = arith.constant 3456 : index
    %kernel_w = arith.constant 1152 : index
    %out_w = arith.constant 13 : index
    %stride_h = arith.constant 4992 : index
    %step_w = arith.constant 384 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 13 : index
    %extent_h = arith.constant 13 : index
    %shift_h = arith.constant 12 : index
    %pad_w = arith.constant 384 : index
    %limit_w = arith.constant 5375 : index
    %extent_w = arith.constant 4992 : index
    %shift_w = arith.constant 4608 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 384 : index
    %store_capacity = arith.constant 66453504 : index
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
          %x = memref.load %input[%address] : memref<66453504xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1327104xf32>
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
          memref.store %stored, %output[%store_address] : memref<66453504xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc_2(%weight: memref<884736xf32>, %krsc: memref<884736xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 884736 : index
    %channels = arith.constant 384 : index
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
      %w = memref.load %weight[%index] : memref<884736xf32>
      memref.store %w, %krsc[%i] : memref<884736xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<66453504xf32>, %weight: memref<884736xf32>, %output: memref<44302336xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 64896 : index
    %batch_stride = arith.constant 64896 : index
    %out_length = arith.constant 169 : index
    %terms = arith.constant 3456 : index
    %taps = arith.constant 3456 : index
    %kernel_w = arith.constant 1152 : index
    %out_w = arith.constant 13 : index
    %stride_h = arith.constant 4992 : index
    %step_w = arith.constant 384 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 13 : index
    %extent_h = arith.constant 13 : index
    %shift_h = arith.constant 12 : index
    %pad_w = arith.constant 384 : index
    %limit_w = arith.constant 5375 : index
    %extent_w = arith.constant 4992 : index
    %shift_w = arith.constant 4608 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 44302336 : index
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
          %x = memref.load %input[%address] : memref<66453504xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<884736xf32>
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
          memref.store %stored, %output[%store_address] : memref<44302336xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_1(%src: memref<44302336xf32>, %bias: memref<256xf32>, %dst: memref<44302336xf32>, %count: index) {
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
      %x = memref.load %src[%i] : memref<44302336xf32>
      %b = memref.load %bias[%c] : memref<256xf32>
      %v0 = arith.addf %x, %b : f32
      %pos = arith.cmpf ogt, %v0, %zf : f32
      %v1 = arith.select %pos, %v0, %zf : f32
      memref.store %v1, %dst[%i] : memref<44302336xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_max_pool_0(%x: memref<44302336xf32>, %out: memref<9437184xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c64 = arith.constant 64 : index
    %c6 = arith.constant 6 : index
    %c13 = arith.constant 13 : index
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
      %pb_0_0 = arith.addi %pc_0_0, %cbase : index
      %addr_0_0 = arith.addi %pb_0_0, %l4 : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<44302336xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %inx_0_1 = arith.cmpi ult, %px_0_1, %c13 : index
      %cx_0_1 = arith.remui %px_0_1, %c13 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c256 : index
      %pb_0_1 = arith.addi %pc_0_1, %cbase : index
      %addr_0_1 = arith.addi %pb_0_1, %l4 : index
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
      %pb_0_2 = arith.addi %pc_0_2, %cbase : index
      %addr_0_2 = arith.addi %pb_0_2, %l4 : index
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
      %pb_1_0 = arith.addi %pc_1_0, %cbase : index
      %addr_1_0 = arith.addi %pb_1_0, %l4 : index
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
      %pb_1_1 = arith.addi %pc_1_1, %cbase : index
      %addr_1_1 = arith.addi %pb_1_1, %l4 : index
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
      %pb_1_2 = arith.addi %pc_1_2, %cbase : index
      %addr_1_2 = arith.addi %pb_1_2, %l4 : index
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
      %pb_2_0 = arith.addi %pc_2_0, %cbase : index
      %addr_2_0 = arith.addi %pb_2_0, %l4 : index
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
      %pb_2_1 = arith.addi %pc_2_1, %cbase : index
      %addr_2_1 = arith.addi %pb_2_1, %l4 : index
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
      %pb_2_2 = arith.addi %pc_2_2, %cbase : index
      %addr_2_2 = arith.addi %pb_2_2, %l4 : index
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

  func.func @direct_rne_gemm(%a: memref<9437184xf32>, %b: memref<37748736xf32>, %c: memref<4194304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 9216 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 9216 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<9437184xf32>
          %bv = memref.load %b[%b_index] : memref<37748736xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @nhwc_bias_tail_2(%src: memref<4194304xf32>, %bias: memref<4096xf32>, %dst: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %cOC4 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %g4 = arith.divui %i, %c4 : index
      %l4 = arith.remui %i, %c4 : index
      %cp = arith.remui %g4, %cOC4 : index
      %cbase = arith.muli %cp, %c4 : index
      %c = arith.addi %cbase, %l4 : index
      %x = memref.load %src[%i] : memref<4194304xf32>
      %b = memref.load %bias[%c] : memref<4096xf32>
      %v0 = arith.addf %x, %b : f32
      memref.store %v0, %dst[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      memref.store %r, %buf0[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @direct_rne_gemm_0(%a: memref<4194304xf32>, %b: memref<16777216xf32>, %c: memref<4194304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 4096 : index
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
          %bv = memref.load %b[%b_index] : memref<16777216xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials(%a: memref<4194304xf32>, %b: memref<4096000xf32>, %c: memref<4096000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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

  func.func @split_reduce(%w: memref<4096000xf32>, %out: memref<1024000xf32>, %bias: memref<1000xf32>, %rows: index) {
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
