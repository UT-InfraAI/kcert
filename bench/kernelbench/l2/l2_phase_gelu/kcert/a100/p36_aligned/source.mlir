module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<73728xf32>, %b0: memref<128xf32>, %bias: memref<1xf32>, %x0: memref<16908288xf32>, %x1: memref<17040384xf32>, %w0: memref<8192xf32>, %w1: memref<16384xf32>, %w2: memref<16384xf32>, %w3: memref<32768xf32>, %out: memref<4096xf32>, %rows: index, %images: index, %gather13_count: index) {
    %c8256 = arith.constant 8256 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c2 = arith.constant 2 : index
    %scaled_rows_8256 = arith.muli %rows, %c8256 : index
    %scaled_rows_4 = arith.muli %rows, %c4 : index
    %scaled_rows_8 = arith.muli %rows, %c8 : index
    %scaled_rows_16 = arith.muli %rows, %c16 : index
    %scaled_rows_2 = arith.muli %rows, %c2 : index
    %y0 = memref.alloc() : memref<33816576xf32>
    %y1 = memref.alloc() : memref<33816576xf32>
    %y2 = memref.alloc() : memref<33554432xf32>
    %y3 = memref.alloc() : memref<33554432xf32>
    %minimum = memref.alloc() : memref<1048576xf32>
    %sum = memref.alloc() : memref<4096xf32>
    func.call @gather0(%x, %x0, %scaled_rows_8256) {kcert.stage = "gather02"} : (memref<16777216xf32>, memref<16908288xf32>, index) -> ()
    func.call @gather1(%x, %x1, %gather13_count) {kcert.stage = "gather13"} : (memref<16777216xf32>, memref<17040384xf32>, index) -> ()
    func.call @pack0(%w, %w0, %scaled_rows_4) {kcert.stage = "pack0"} : (memref<73728xf32>, memref<8192xf32>, index) -> ()
    func.call @pack(%w, %w1, %w2, %scaled_rows_8) {kcert.stage = "pack"} : (memref<73728xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @pack3(%w, %w3, %scaled_rows_16) {kcert.stage = "pack3"} : (memref<73728xf32>, memref<32768xf32>, index) -> ()
    func.call @conv2d(%x0, %w0, %y0, %rows) {kcert.stage = "phase0"} : (memref<16908288xf32>, memref<8192xf32>, memref<33816576xf32>, index) -> ()
    func.call @conv2d_0(%x1, %w1, %y1, %rows) {kcert.stage = "phase1"} : (memref<17040384xf32>, memref<16384xf32>, memref<33816576xf32>, index) -> ()
    func.call @conv2d_1(%x0, %w2, %y2, %rows) {kcert.stage = "phase2"} : (memref<16908288xf32>, memref<16384xf32>, memref<33554432xf32>, index) -> ()
    func.call @conv2d_2(%x1, %w3, %y3, %rows) {kcert.stage = "phase3"} : (memref<17040384xf32>, memref<32768xf32>, memref<33554432xf32>, index) -> ()
    func.call @minimum(%y0, %y1, %y2, %y3, %b0, %minimum, %images) {kcert.stage = "minimum"} : (memref<33816576xf32>, memref<33816576xf32>, memref<33554432xf32>, memref<33554432xf32>, memref<128xf32>, memref<1048576xf32>, index) -> ()
    func.call @height_sum(%minimum, %sum, %images) {kcert.stage = "sum"} : (memref<1048576xf32>, memref<4096xf32>, index) -> ()
    func.call @out(%sum, %bias, %out, %scaled_rows_2) {kcert.stage = "out"} : (memref<4096xf32>, memref<1xf32>, memref<4096xf32>, index) -> ()
    return
  }

  func.func @gather0(%x: memref<16777216xf32>, %x0: memref<16908288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c16512 = arith.constant 16512 : index
    %c128 = arith.constant 128 : index
    %c1048576 = arith.constant 1048576 : index
    %c16384 = arith.constant 16384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %ic = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c16512 : index
      %pos = arith.remui %pixel, %c16512 : index
      %h = arith.divui %pos, %c128 : index
      %w = arith.remui %pos, %c128 : index
      %safe_h = arith.remui %h, %c128 : index
      %safe_w = arith.remui %w, %c128 : index
      %image = arith.muli %batch, %c1048576 : index
      %channel = arith.muli %ic, %c16384 : index
      %plane = arith.addi %image, %channel : index
      %row = arith.muli %safe_h, %c128 : index
      %row_base = arith.addi %plane, %row : index
      %addr = arith.addi %row_base, %safe_w : index
      %original = memref.load %x[%addr] : memref<16777216xf32>
      %inside_h = arith.cmpi ult, %h, %c128 : index
      %inside_w = arith.cmpi ult, %w, %c128 : index
      %inside = arith.andi %inside_h, %inside_w : i1
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %x0[%i] : memref<16908288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @gather1(%x: memref<16777216xf32>, %x1: memref<17040384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c16641 = arith.constant 16641 : index
    %c129 = arith.constant 129 : index
    %c128 = arith.constant 128 : index
    %c1048576 = arith.constant 1048576 : index
    %c16384 = arith.constant 16384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %ic = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c16641 : index
      %pos = arith.remui %pixel, %c16641 : index
      %h = arith.divui %pos, %c129 : index
      %w = arith.remui %pos, %c129 : index
      %safe_h = arith.remui %h, %c128 : index
      %safe_w = arith.remui %w, %c128 : index
      %image = arith.muli %batch, %c1048576 : index
      %channel = arith.muli %ic, %c16384 : index
      %plane = arith.addi %image, %channel : index
      %row = arith.muli %safe_h, %c128 : index
      %row_base = arith.addi %plane, %row : index
      %addr = arith.addi %row_base, %safe_w : index
      %original = memref.load %x[%addr] : memref<16777216xf32>
      %inside_h = arith.cmpi ult, %h, %c128 : index
      %inside_w = arith.cmpi ult, %w, %c128 : index
      %inside = arith.andi %inside_h, %inside_w : i1
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %x1[%i] : memref<17040384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack0(%w: memref<73728xf32>, %w0: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c128 = arith.constant 128 : index
    %c73728 = arith.constant 73728 : index
    %c8192 = arith.constant 8192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %kw0 = arith.remui %t, %one : index
      %h_row0 = arith.divui %t, %one : index
      %kh0 = arith.remui %h_row0, %one : index
      %oc0 = arith.divui %h_row0, %one : index
      %th_delta0 = arith.muli %kh0, %one : index
      %tw_delta0 = arith.muli %kw0, %one : index
      %th_sum0 = arith.addi %th_delta0, %one : index
      %tw_sum0 = arith.addi %tw_delta0, %one : index
      %th0 = arith.remui %th_sum0, %c3 : index
      %tw0 = arith.remui %tw_sum0, %c3 : index
      %ic_base0 = arith.muli %ic, %c128 : index
      %ic_oc0 = arith.addi %ic_base0, %oc0 : index
      %h_base0 = arith.muli %ic_oc0, %c3 : index
      %h0 = arith.addi %h_base0, %th0 : index
      %w_base0 = arith.muli %h0, %c3 : index
      %addr0 = arith.addi %w_base0, %tw0 : index
      %safe0 = arith.remui %addr0, %c73728 : index
      %original0 = memref.load %w[%safe0] : memref<73728xf32>
      %inside0 = arith.cmpi ult, %i, %c8192 : index
      %word0 = arith.select %inside0, %original0, %f00000000 : f32
      memref.store %word0, %w0[%i] : memref<8192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack(%w: memref<73728xf32>, %w1: memref<16384xf32>, %w2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c128 = arith.constant 128 : index
    %c73728 = arith.constant 73728 : index
    %c16384 = arith.constant 16384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %kw1 = arith.remui %t, %c2 : index
      %h_row1 = arith.divui %t, %c2 : index
      %kh1 = arith.remui %h_row1, %one : index
      %oc1 = arith.divui %h_row1, %one : index
      %th_delta1 = arith.muli %kh1, %one : index
      %tw_delta1 = arith.muli %kw1, %one : index
      %th_sum1 = arith.addi %th_delta1, %one : index
      %tw_sum1 = arith.addi %tw_delta1, %c2 : index
      %th1 = arith.remui %th_sum1, %c3 : index
      %tw1 = arith.remui %tw_sum1, %c3 : index
      %ic_base1 = arith.muli %ic, %c128 : index
      %ic_oc1 = arith.addi %ic_base1, %oc1 : index
      %h_base1 = arith.muli %ic_oc1, %c3 : index
      %h1 = arith.addi %h_base1, %th1 : index
      %w_base1 = arith.muli %h1, %c3 : index
      %addr1 = arith.addi %w_base1, %tw1 : index
      %safe1 = arith.remui %addr1, %c73728 : index
      %original1 = memref.load %w[%safe1] : memref<73728xf32>
      %inside1 = arith.cmpi ult, %i, %c16384 : index
      %word1 = arith.select %inside1, %original1, %f00000000 : f32
      memref.store %word1, %w1[%i] : memref<16384xf32>
      %kw2 = arith.remui %t, %one : index
      %h_row2 = arith.divui %t, %one : index
      %kh2 = arith.remui %h_row2, %c2 : index
      %oc2 = arith.divui %h_row2, %c2 : index
      %th_delta2 = arith.muli %kh2, %one : index
      %tw_delta2 = arith.muli %kw2, %one : index
      %th_sum2 = arith.addi %th_delta2, %c2 : index
      %tw_sum2 = arith.addi %tw_delta2, %one : index
      %th2 = arith.remui %th_sum2, %c3 : index
      %tw2 = arith.remui %tw_sum2, %c3 : index
      %ic_base2 = arith.muli %ic, %c128 : index
      %ic_oc2 = arith.addi %ic_base2, %oc2 : index
      %h_base2 = arith.muli %ic_oc2, %c3 : index
      %h2 = arith.addi %h_base2, %th2 : index
      %w_base2 = arith.muli %h2, %c3 : index
      %addr2 = arith.addi %w_base2, %tw2 : index
      %safe2 = arith.remui %addr2, %c73728 : index
      %original2 = memref.load %w[%safe2] : memref<73728xf32>
      %inside2 = arith.cmpi ult, %i, %c16384 : index
      %word2 = arith.select %inside2, %original2, %f00000000 : f32
      memref.store %word2, %w2[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack3(%w: memref<73728xf32>, %w3: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c128 = arith.constant 128 : index
    %c73728 = arith.constant 73728 : index
    %c32768 = arith.constant 32768 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %kw3 = arith.remui %t, %c2 : index
      %h_row3 = arith.divui %t, %c2 : index
      %kh3 = arith.remui %h_row3, %c2 : index
      %oc3 = arith.divui %h_row3, %c2 : index
      %th_delta3 = arith.muli %kh3, %one : index
      %tw_delta3 = arith.muli %kw3, %one : index
      %th_sum3 = arith.addi %th_delta3, %c2 : index
      %tw_sum3 = arith.addi %tw_delta3, %c2 : index
      %th3 = arith.remui %th_sum3, %c3 : index
      %tw3 = arith.remui %tw_sum3, %c3 : index
      %ic_base3 = arith.muli %ic, %c128 : index
      %ic_oc3 = arith.addi %ic_base3, %oc3 : index
      %h_base3 = arith.muli %ic_oc3, %c3 : index
      %h3 = arith.addi %h_base3, %th3 : index
      %w_base3 = arith.muli %h3, %c3 : index
      %addr3 = arith.addi %w_base3, %tw3 : index
      %safe3 = arith.remui %addr3, %c73728 : index
      %original3 = memref.load %w[%safe3] : memref<73728xf32>
      %inside3 = arith.cmpi ult, %i, %c32768 : index
      %word3 = arith.select %inside3, %original3, %f00000000 : f32
      memref.store %word3, %w3[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<16908288xf32>, %weight: memref<8192xf32>, %output: memref<33816576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1056768 : index
    %batch_stride = arith.constant 1056768 : index
    %out_length = arith.constant 16512 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 64 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8192 : index
    %step_w = arith.constant 64 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16908288xf32>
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
        memref.store %sum, %output[%out_index] : memref<33816576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_0(%input: memref<17040384xf32>, %weight: memref<16384xf32>, %output: memref<33816576xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1065024 : index
    %batch_stride = arith.constant 1065024 : index
    %out_length = arith.constant 16512 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8256 : index
    %step_w = arith.constant 64 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<17040384xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<33816576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_1(%input: memref<16908288xf32>, %weight: memref<16384xf32>, %output: memref<33554432xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1056768 : index
    %batch_stride = arith.constant 1056768 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8192 : index
    %step_w = arith.constant 64 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16908288xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_2(%input: memref<17040384xf32>, %weight: memref<32768xf32>, %output: memref<33554432xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1065024 : index
    %batch_stride = arith.constant 1065024 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8256 : index
    %step_w = arith.constant 64 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<17040384xf32>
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
        memref.store %sum, %output[%out_index] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @minimum(%y0: memref<33816576xf32>, %y1: memref<33816576xf32>, %y2: memref<33554432xf32>, %y3: memref<33554432xf32>, %b0: memref<128xf32>, %minimum: memref<1048576xf32>, %images: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c65536 = arith.constant 65536 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c16512 = arith.constant 16512 : index
    %c16384 = arith.constant 16384 : index
    %c2113536 = arith.constant 2113536 : index
    %c2097152 = arith.constant 2097152 : index
    %f7f800000 = arith.constant 0x7F800000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %r = %zero to %images step %one {
      %base0 = arith.muli %r, %c2113536 : index
      %base1 = arith.muli %r, %c2097152 : index
      %out_base = arith.muli %r, %c65536 : index
      scf.for %column = %zero to %c65536 step %one {
        %h = arith.divui %column, %c256 : index
        %w = arith.remui %column, %c256 : index
        %hq = arith.divui %h, %c2 : index
        %wq = arith.divui %w, %c2 : index
        %hr = arith.remui %h, %c2 : index
        %wr = arith.remui %w, %c2 : index
        %hbase0 = arith.muli %hq, %c128 : index
        %local0 = arith.addi %hbase0, %wq : index
        %even_h = arith.cmpi eq, %hr, %zero : index
        %even_w = arith.cmpi eq, %wr, %zero : index
        %folded = scf.for %k = %zero to %c128 step %one iter_args(%acc = %f7f800000) -> (f32) {
          %offset0 = arith.muli %k, %c16512 : index
          %row0 = arith.addi %base0, %offset0 : index
          %offset1 = arith.muli %k, %c16384 : index
          %row1 = arith.addi %base1, %offset1 : index
          %addr0 = arith.addi %row0, %local0 : index
          %v0 = memref.load %y0[%addr0] : memref<33816576xf32>
          %addr1 = arith.addi %row0, %local0 : index
          %v1 = memref.load %y1[%addr1] : memref<33816576xf32>
          %addr2 = arith.addi %row1, %local0 : index
          %v2 = memref.load %y2[%addr2] : memref<33554432xf32>
          %addr3 = arith.addi %row1, %local0 : index
          %v3 = memref.load %y3[%addr3] : memref<33554432xf32>
          %even = arith.select %even_w, %v0, %v1 : f32
          %odd = arith.select %even_w, %v2, %v3 : f32
          %word = arith.select %even_h, %even, %odd : f32
          %bias = memref.load %b0[%k] : memref<128xf32>
          %biased = arith.addf %word, %bias : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %scaled = arith.mulf %biased, %f3f800000 : f32
          %keep_acc = arith.cmpf ole, %acc, %scaled : f32
          %picked = arith.select %keep_acc, %acc, %scaled : f32
          %next = arith.select %acc_ordered, %picked, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_idx = arith.addi %out_base, %column : index
        memref.store %folded, %minimum[%out_idx] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @height_sum(%input: memref<1048576xf32>, %output: memref<4096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 256 : index
    %count = arith.constant 256 : index
    %pitch = arith.constant 256 : index
    %row_stride = arith.constant 65536 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<1048576xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%sum: memref<4096xf32>, %bias: memref<1xf32>, %out: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %sum[%i] : memref<4096xf32>
      %z2 = arith.mulf %w1, %f3f3504f3 : f32
      %erf3 = math.erf %z2 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h4 = arith.mulf %w1, %f3f000000 : f32
      %w5 = arith.addf %f3f800000, %erf3 : f32
      %g6 = arith.mulf %h4, %w5 : f32
      %w7 = memref.load %bias[%zero] : memref<1xf32>
      %v8 = arith.addf %g6, %w7 : f32
      memref.store %v8, %out[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }
}
