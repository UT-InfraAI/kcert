module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s10: memref<4194304xf32>, %s0: memref<150xf32>, %s1: memref<6xf32>, %s2: memref<2400xf32>, %s3: memref<16xf32>, %s4: memref<48000xf32>, %s5: memref<120xf32>, %s6: memref<10080xf32>, %s7: memref<84xf32>, %s8: memref<1680xf32>, %s23: memref<81920xf32>, %s9: memref<20xf32>) {
    %c24576 = arith.constant 24576 : index
    %c4096 = arith.constant 4096 : index
    %c65536 = arith.constant 65536 : index
    %c6553600 = arith.constant 6553600 : index
    %c8192 = arith.constant 8192 : index
    %c120 = arith.constant 120 : index
    %c200 = arith.constant 200 : index
    %c84 = arith.constant 84 : index
    %c20 = arith.constant 20 : index
    %s12 = memref.alloc() : memref<19267584xf32>
    %s13 = memref.alloc() : memref<4816896xf32>
    %s16 = memref.alloc() : memref<6553600xf32>
    %s17 = memref.alloc() : memref<1638400xf32>
    %ws_s19_983040_s6 = memref.alloc() : memref<983040xf32>
    %s20 = memref.alloc() : memref<491520xf32>
    %s22 = memref.alloc() : memref<344064xf32>
    func.call @conv_folds(%s10, %s0, %s1, %s12, %c24576) {kcert.stage = "s0_archived_conv_folds"} : (memref<4194304xf32>, memref<150xf32>, memref<6xf32>, memref<19267584xf32>, index) -> ()
    func.call @pool(%s12, %s13, %c4096) {kcert.stage = "s2_archived_pool"} : (memref<19267584xf32>, memref<4816896xf32>, index) -> ()
    func.call @conv2d(%s13, %s2, %s16, %c65536) {kcert.stage = "s3_archived_conv_direct_0"} : (memref<4816896xf32>, memref<2400xf32>, memref<6553600xf32>, index) -> ()
    func.call @conv_epilogue(%s16, %s3, %c6553600) {kcert.stage = "s3_archived_conv_direct_1"} : (memref<6553600xf32>, memref<16xf32>, index) -> ()
    func.call @pool_0(%s16, %s17, %c4096) {kcert.stage = "s5_archived_pool"} : (memref<6553600xf32>, memref<1638400xf32>, index) -> ()
    func.call @split_partials(%s17, %s4, %ws_s19_983040_s6, %c8192, %c120, %c200) {kcert.stage = "s6_archived_gemm_splitk_0"} : (memref<1638400xf32>, memref<48000xf32>, memref<983040xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s19_983040_s6, %s20, %s5, %c4096) {kcert.stage = "s6_archived_gemm_splitk_1"} : (memref<983040xf32>, memref<491520xf32>, memref<120xf32>, index) -> ()
    func.call @l3_addmm(%s20, %s6, %s22, %s7, %c4096, %c84, %c120) {kcert.stage = "s8_archived_gemm_tiles"} : (memref<491520xf32>, memref<10080xf32>, memref<344064xf32>, memref<84xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s22, %s8, %s23, %s9, %c4096, %c20, %c84) {kcert.stage = "s10_archived_gemm_folds"} : (memref<344064xf32>, memref<1680xf32>, memref<81920xf32>, memref<20xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_folds(%input: memref<4194304xf32>, %weight: memref<150xf32>, %bias: memref<6xf32>, %output: memref<19267584xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c6 = arith.constant 6 : index
    %c1024 = arith.constant 1024 : index
    %c25 = arith.constant 25 : index
    %c784 = arith.constant 784 : index
    %c28 = arith.constant 28 : index
    %c5 = arith.constant 5 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c6 : index
      %channel = arith.remui %r, %c6 : index
      %group = arith.divui %channel, %c6 : index
      %bbase = arith.muli %batch, %c1024 : index
      %gbase = arith.muli %group, %c1024 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c25 : index
      %obase = arith.muli %r, %c784 : index
      scf.for %p = %zero to %c784 step %one {
        %oh = arith.divui %p, %c28 : index
        %ow = arith.remui %p, %c28 : index
        %sum = scf.for %t = %zero to %c25 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c25 : index
          %tap = arith.remui %t, %c25 : index
          %kh = arith.divui %tap, %c5 : index
          %kw = arith.remui %tap, %c5 : index
          %pc_h = arith.addi %oh, %kh : index
          %pc_w = arith.addi %ow, %kw : index
          %chan = arith.muli %icl, %c1024 : index
          %rowo = arith.muli %pc_h, %c32 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %pc_w : index
          %xl = memref.load %input[%address] : memref<4194304xf32>
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<150xf32>
          %next = math.fma %xl, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bv = memref.load %bias[%channel] : memref<6xf32>
        %biased = arith.addf %sum, %bv : f32
        %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
        %er0 = arith.select %ep0, %f00000000, %biased : f32
        %oidx = arith.addi %obase, %p : index
        memref.store %er0, %output[%oidx] : memref<19267584xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%input: memref<19267584xf32>, %output: memref<4816896xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 28 : index
    %width = arith.constant 28 : index
    %plane = arith.constant 784 : index
    %outputs = arith.constant 196 : index
    %inner = arith.constant 1176 : index
    %outer_pitch = arith.constant 4704 : index
    %output_width = arith.constant 14 : index
    %window_width = arith.constant 2 : index
    %window_count = arith.constant 4 : index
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
          %loaded = memref.load %input[%address] : memref<19267584xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<4816896xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<4816896xf32>, %weight: memref<2400xf32>, %output: memref<6553600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 196 : index
    %batch_stride = arith.constant 1176 : index
    %out_length = arith.constant 100 : index
    %terms = arith.constant 150 : index
    %taps = arith.constant 25 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 10 : index
    %stride_h = arith.constant 14 : index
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
          %x = memref.load %input[%address] : memref<4816896xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2400xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<6553600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<6553600xf32>, %bias: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c100 = arith.constant 100 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<6553600xf32>
      %plane = arith.divui %i, %c100 : index
      %channel = arith.remui %plane, %c16 : index
      %bv = memref.load %bias[%channel] : memref<16xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<6553600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<6553600xf32>, %output: memref<1638400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 10 : index
    %width = arith.constant 10 : index
    %plane = arith.constant 100 : index
    %outputs = arith.constant 25 : index
    %inner = arith.constant 400 : index
    %outer_pitch = arith.constant 1600 : index
    %output_width = arith.constant 5 : index
    %window_width = arith.constant 2 : index
    %window_count = arith.constant 4 : index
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
          %loaded = memref.load %input[%address] : memref<6553600xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<1638400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials(%a: memref<1638400xf32>, %b: memref<48000xf32>, %c: memref<983040xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 400 : index
    %n = arith.constant 120 : index
    %pb = arith.constant 400 : index
    %rb = arith.constant 4096 : index
    %sb = arith.constant 200 : index
    %sa = arith.constant 200 : index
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
          %av = memref.load %a[%a_index] : memref<1638400xf32>
          %bv = memref.load %b[%b_index] : memref<48000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<983040xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<983040xf32>, %out: memref<491520xf32>, %bias: memref<120xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 120 : index
    %slice_pitch = arith.constant 491520 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<983040xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<120xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %p1 = arith.cmpf ole, %t0, %f0 : f32
        %t1 = arith.select %p1, %f0, %t0 : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t1, %out[%out_index] : memref<491520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm(%a: memref<491520xf32>, %b: memref<10080xf32>, %c: memref<344064xf32>, %bias: memref<84xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 120 : index
    %n = arith.constant 84 : index
    %pb = arith.constant 120 : index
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
          %av = memref.load %a[%a_index] : memref<491520xf32>
          %bv = memref.load %b[%b_index] : memref<10080xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<84xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<344064xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_0(%a: memref<344064xf32>, %b: memref<1680xf32>, %c: memref<81920xf32>, %bias: memref<20xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 84 : index
    %n = arith.constant 20 : index
    %pb = arith.constant 84 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<344064xf32>
          %bv = memref.load %b[%b_index] : memref<1680xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<20xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<81920xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
