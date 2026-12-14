module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %w: memref<131072xf32>, %b0: memref<128xf32>, %x0: memref<36225024xf32>, %w0: memref<32768xf32>, %w1: memref<32768xf32>, %w2: memref<32768xf32>, %w3: memref<32768xf32>, %out: memref<276889600xf32>, %rows: index) {
    %c2211 = arith.constant 2211 : index
    %c2 = arith.constant 2 : index
    %c16900 = arith.constant 16900 : index
    %scaled_rows_2211 = arith.muli %rows, %c2211 : index
    %scaled_rows_2 = arith.muli %rows, %c2 : index
    %scaled_rows_16900 = arith.muli %rows, %c16900 : index
    %y0 = memref.alloc() : memref<70287360xf32>
    %y1 = memref.alloc() : memref<70287360xf32>
    %y2 = memref.alloc() : memref<70287360xf32>
    %y3 = memref.alloc() : memref<70287360xf32>
    func.call @gather(%x, %x0, %scaled_rows_2211) {kcert.stage = "gather"} : (memref<33554432xf32>, memref<36225024xf32>, index) -> ()
    func.call @pack(%w, %w0, %w1, %w2, %w3, %scaled_rows_2) {kcert.stage = "pack"} : (memref<131072xf32>, memref<32768xf32>, memref<32768xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @conv2d(%x0, %w0, %y0, %rows) {kcert.stage = "phase0"} : (memref<36225024xf32>, memref<32768xf32>, memref<70287360xf32>, index) -> ()
    func.call @conv2d(%x0, %w1, %y1, %rows) {kcert.stage = "phase1"} : (memref<36225024xf32>, memref<32768xf32>, memref<70287360xf32>, index) -> ()
    func.call @conv2d(%x0, %w2, %y2, %rows) {kcert.stage = "phase2"} : (memref<36225024xf32>, memref<32768xf32>, memref<70287360xf32>, index) -> ()
    func.call @conv2d(%x0, %w3, %y3, %rows) {kcert.stage = "phase3"} : (memref<36225024xf32>, memref<32768xf32>, memref<70287360xf32>, index) -> ()
    func.call @interleave(%y0, %y1, %y2, %y3, %b0, %out, %rows, %scaled_rows_16900) {kcert.stage = "interleave"} : (memref<70287360xf32>, memref<70287360xf32>, memref<70287360xf32>, memref<70287360xf32>, memref<128xf32>, memref<276889600xf32>, index, index) -> ()
    return
  }

  func.func @gather(%x: memref<33554432xf32>, %x0: memref<36225024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c4422 = arith.constant 4422 : index
    %c67 = arith.constant 67 : index
    %c63 = arith.constant 63 : index
    %c262144 = arith.constant 262144 : index
    %c4096 = arith.constant 4096 : index
    %c65 = arith.constant 65 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %ic = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c4422 : index
      %pos = arith.remui %pixel, %c4422 : index
      %h = arith.divui %pos, %c67 : index
      %w = arith.remui %pos, %c67 : index
      %src_h = arith.addi %h, %c63 : index
      %src_w = arith.addi %w, %c63 : index
      %safe_h = arith.remui %src_h, %c64 : index
      %safe_w = arith.remui %src_w, %c64 : index
      %image = arith.muli %batch, %c262144 : index
      %channel = arith.muli %ic, %c4096 : index
      %plane = arith.addi %image, %channel : index
      %row = arith.muli %safe_h, %c64 : index
      %row_base = arith.addi %plane, %row : index
      %addr = arith.addi %row_base, %safe_w : index
      %original = memref.load %x[%addr] : memref<33554432xf32>
      %lower_h = arith.cmpi uge, %h, %one : index
      %lower_w = arith.cmpi uge, %w, %one : index
      %upper_h = arith.cmpi ult, %h, %c65 : index
      %upper_w = arith.cmpi ult, %w, %c65 : index
      %valid_h = arith.andi %lower_h, %upper_h : i1
      %valid_w = arith.andi %lower_w, %upper_w : i1
      %inside = arith.andi %valid_h, %valid_w : i1
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %x0[%i] : memref<36225024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack(%w: memref<131072xf32>, %w0: memref<32768xf32>, %w1: memref<32768xf32>, %w2: memref<32768xf32>, %w3: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c128 = arith.constant 128 : index
    %c131072 = arith.constant 131072 : index
    %c32768 = arith.constant 32768 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %kw0 = arith.remui %t, %c2 : index
      %h_row0 = arith.divui %t, %c2 : index
      %kh0 = arith.remui %h_row0, %c2 : index
      %oc0 = arith.divui %h_row0, %c2 : index
      %th_delta0 = arith.muli %kh0, %c2 : index
      %tw_delta0 = arith.muli %kw0, %c2 : index
      %th_sum0 = arith.addi %th_delta0, %c2 : index
      %tw_sum0 = arith.addi %tw_delta0, %c2 : index
      %th0 = arith.remui %th_sum0, %c4 : index
      %tw0 = arith.remui %tw_sum0, %c4 : index
      %ic_base0 = arith.muli %ic, %c128 : index
      %ic_oc0 = arith.addi %ic_base0, %oc0 : index
      %h_base0 = arith.muli %ic_oc0, %c4 : index
      %h0 = arith.addi %h_base0, %th0 : index
      %w_base0 = arith.muli %h0, %c4 : index
      %addr0 = arith.addi %w_base0, %tw0 : index
      %safe0 = arith.remui %addr0, %c131072 : index
      %original0 = memref.load %w[%safe0] : memref<131072xf32>
      %inside0 = arith.cmpi ult, %i, %c32768 : index
      %word0 = arith.select %inside0, %original0, %f00000000 : f32
      memref.store %word0, %w0[%i] : memref<32768xf32>
      %kw1 = arith.remui %t, %c2 : index
      %h_row1 = arith.divui %t, %c2 : index
      %kh1 = arith.remui %h_row1, %c2 : index
      %oc1 = arith.divui %h_row1, %c2 : index
      %th_delta1 = arith.muli %kh1, %c2 : index
      %tw_delta1 = arith.muli %kw1, %c2 : index
      %th_sum1 = arith.addi %th_delta1, %c2 : index
      %tw_sum1 = arith.addi %tw_delta1, %c3 : index
      %th1 = arith.remui %th_sum1, %c4 : index
      %tw1 = arith.remui %tw_sum1, %c4 : index
      %ic_base1 = arith.muli %ic, %c128 : index
      %ic_oc1 = arith.addi %ic_base1, %oc1 : index
      %h_base1 = arith.muli %ic_oc1, %c4 : index
      %h1 = arith.addi %h_base1, %th1 : index
      %w_base1 = arith.muli %h1, %c4 : index
      %addr1 = arith.addi %w_base1, %tw1 : index
      %safe1 = arith.remui %addr1, %c131072 : index
      %original1 = memref.load %w[%safe1] : memref<131072xf32>
      %inside1 = arith.cmpi ult, %i, %c32768 : index
      %word1 = arith.select %inside1, %original1, %f00000000 : f32
      memref.store %word1, %w1[%i] : memref<32768xf32>
      %kw2 = arith.remui %t, %c2 : index
      %h_row2 = arith.divui %t, %c2 : index
      %kh2 = arith.remui %h_row2, %c2 : index
      %oc2 = arith.divui %h_row2, %c2 : index
      %th_delta2 = arith.muli %kh2, %c2 : index
      %tw_delta2 = arith.muli %kw2, %c2 : index
      %th_sum2 = arith.addi %th_delta2, %c3 : index
      %tw_sum2 = arith.addi %tw_delta2, %c2 : index
      %th2 = arith.remui %th_sum2, %c4 : index
      %tw2 = arith.remui %tw_sum2, %c4 : index
      %ic_base2 = arith.muli %ic, %c128 : index
      %ic_oc2 = arith.addi %ic_base2, %oc2 : index
      %h_base2 = arith.muli %ic_oc2, %c4 : index
      %h2 = arith.addi %h_base2, %th2 : index
      %w_base2 = arith.muli %h2, %c4 : index
      %addr2 = arith.addi %w_base2, %tw2 : index
      %safe2 = arith.remui %addr2, %c131072 : index
      %original2 = memref.load %w[%safe2] : memref<131072xf32>
      %inside2 = arith.cmpi ult, %i, %c32768 : index
      %word2 = arith.select %inside2, %original2, %f00000000 : f32
      memref.store %word2, %w2[%i] : memref<32768xf32>
      %kw3 = arith.remui %t, %c2 : index
      %h_row3 = arith.divui %t, %c2 : index
      %kh3 = arith.remui %h_row3, %c2 : index
      %oc3 = arith.divui %h_row3, %c2 : index
      %th_delta3 = arith.muli %kh3, %c2 : index
      %tw_delta3 = arith.muli %kw3, %c2 : index
      %th_sum3 = arith.addi %th_delta3, %c3 : index
      %tw_sum3 = arith.addi %tw_delta3, %c3 : index
      %th3 = arith.remui %th_sum3, %c4 : index
      %tw3 = arith.remui %tw_sum3, %c4 : index
      %ic_base3 = arith.muli %ic, %c128 : index
      %ic_oc3 = arith.addi %ic_base3, %oc3 : index
      %h_base3 = arith.muli %ic_oc3, %c4 : index
      %h3 = arith.addi %h_base3, %th3 : index
      %w_base3 = arith.muli %h3, %c4 : index
      %addr3 = arith.addi %w_base3, %tw3 : index
      %safe3 = arith.remui %addr3, %c131072 : index
      %original3 = memref.load %w[%safe3] : memref<131072xf32>
      %inside3 = arith.cmpi ult, %i, %c32768 : index
      %word3 = arith.select %inside3, %original3, %f00000000 : f32
      memref.store %word3, %w3[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<36225024xf32>, %weight: memref<32768xf32>, %output: memref<70287360xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 283008 : index
    %batch_stride = arith.constant 283008 : index
    %out_length = arith.constant 4290 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 66 : index
    %stride_h = arith.constant 4288 : index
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
          %x = memref.load %input[%address] : memref<36225024xf32>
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
        memref.store %sum, %output[%out_index] : memref<70287360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @interleave(%y0: memref<70287360xf32>, %y1: memref<70287360xf32>, %y2: memref<70287360xf32>, %y3: memref<70287360xf32>, %b0: memref<128xf32>, %out: memref<276889600xf32>, %rows: index, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4290 = arith.constant 4290 : index
    %c128 = arith.constant 128 : index
    %c16900 = arith.constant 16900 : index
    %c130 = arith.constant 130 : index
    %c2 = arith.constant 2 : index
    %c66 = arith.constant 66 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %r = %zero to %rows step %one {
      %phase_plane = arith.muli %r, %c4290 : index
      %oc = arith.remui %r, %c128 : index
      %out_base = arith.muli %r, %c16900 : index
      scf.for %column = %zero to %c16900 step %one {
        %h = arith.divui %column, %c130 : index
        %w = arith.remui %column, %c130 : index
        %hq = arith.divui %h, %c2 : index
        %wq = arith.divui %w, %c2 : index
        %hr = arith.remui %h, %c2 : index
        %wr = arith.remui %w, %c2 : index
        %h_base = arith.muli %hq, %c66 : index
        %phase_row = arith.addi %phase_plane, %h_base : index
        %addr = arith.addi %phase_row, %wq : index
        %even_h = arith.cmpi eq, %hr, %zero : index
        %even_w = arith.cmpi eq, %wr, %zero : index
        %word = scf.for %read = %zero to %one step %one iter_args(%initial = %f00000000) -> (f32) {
          %by_height = scf.if %even_h -> (f32) {
            %by_width0 = scf.if %even_w -> (f32) {
              %phase0 = memref.load %y0[%addr] : memref<70287360xf32>
              scf.yield %phase0 : f32
            } else {
              %phase1 = memref.load %y1[%addr] : memref<70287360xf32>
              scf.yield %phase1 : f32
            }
            scf.yield %by_width0 : f32
          } else {
            %by_width1 = scf.if %even_w -> (f32) {
              %phase2 = memref.load %y2[%addr] : memref<70287360xf32>
              scf.yield %phase2 : f32
            } else {
              %phase3 = memref.load %y3[%addr] : memref<70287360xf32>
              scf.yield %phase3 : f32
            }
            scf.yield %by_width1 : f32
          }
          scf.yield %by_height : f32
        } {kcert.id = "k"}
        %bias = memref.load %b0[%oc] : memref<128xf32>
        %biased1 = arith.addf %word, %bias : f32
        %v2 = arith.addf %biased1, %f3f000000 : f32
        %p3 = arith.cmpf ole, %f00000000, %v2 : f32
        %v4 = arith.select %p3, %f00000000, %v2 : f32
        %z5 = arith.mulf %v4, %f3f3504f3 : f32
        %erf6 = math.erf %z5 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
        %h7 = arith.mulf %v4, %f3f000000 : f32
        %w8 = arith.addf %f3f800000, %erf6 : f32
        %g9 = arith.mulf %h7, %w8 : f32
        %v10 = arith.mulf %g9, %f40000000 : f32
        %out_idx0 = arith.addi %out_base, %column : index
        memref.store %v10, %out[%out_idx0] : memref<276889600xf32>
      } {kcert.id = "col"}
    } {loop_annotation = #llvm.loop_annotation<unroll = <count = 4 : i32>>, kcert.id = "row"}
    return
  }
}
