module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %w: memref<131072xf32>, %conv_bias: memref<128xf32>, %bias: memref<128xf32>, %x0: memref<36773888xf32>, %w0: memref<32768xf32>, %w1: memref<32768xf32>, %w2: memref<32768xf32>, %w3: memref<32768xf32>, %out: memref<272646144xf32>, %pixels: index, %weights: index, %rows: index, %batches: index) {
    %c128 = arith.constant 128 : index
    %c16641 = arith.constant 16641 : index
    %scaled_rows_16641 = arith.muli %rows, %c16641 : index
    %y0 = memref.alloc() : memref<71368704xf32>
    %y1 = memref.alloc() : memref<71368704xf32>
    %y2 = memref.alloc() : memref<71368704xf32>
    %y3 = memref.alloc() : memref<71368704xf32>
    %sums = memref.alloc() : memref<2163200xf32>
    %sigmoid_base = memref.alloc() : memref<128xf32>
    %sigmoid_linear = memref.alloc() : memref<128xf32>
    %sigmoid_quadratic = memref.alloc() : memref<128xf32>
    func.call @gather0(%x, %x0, %pixels) {kcert.stage = "gather_inputs"} : (memref<33554432xf32>, memref<36773888xf32>, index) -> ()
    func.call @pack_weights(%w, %w0, %w1, %w2, %w3, %weights) {kcert.stage = "pack_weights"} : (memref<131072xf32>, memref<32768xf32>, memref<32768xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @conv2d(%x0, %w0, %y0, %rows) {kcert.stage = "run0"} : (memref<36773888xf32>, memref<32768xf32>, memref<71368704xf32>, index) -> ()
    func.call @conv2d(%x0, %w1, %y1, %rows) {kcert.stage = "run1"} : (memref<36773888xf32>, memref<32768xf32>, memref<71368704xf32>, index) -> ()
    func.call @conv2d(%x0, %w2, %y2, %rows) {kcert.stage = "run2"} : (memref<36773888xf32>, memref<32768xf32>, memref<71368704xf32>, index) -> ()
    func.call @conv2d(%x0, %w3, %y3, %rows) {kcert.stage = "run3"} : (memref<36773888xf32>, memref<32768xf32>, memref<71368704xf32>, index) -> ()
    func.call @statistics0(%y0, %conv_bias, %sums, %batches) {kcert.stage = "statistics0"} : (memref<71368704xf32>, memref<128xf32>, memref<2163200xf32>, index) -> ()
    func.call @statistics1(%y1, %conv_bias, %sums, %batches) {kcert.stage = "statistics1"} : (memref<71368704xf32>, memref<128xf32>, memref<2163200xf32>, index) -> ()
    func.call @statistics2(%y2, %conv_bias, %sums, %batches) {kcert.stage = "statistics2"} : (memref<71368704xf32>, memref<128xf32>, memref<2163200xf32>, index) -> ()
    func.call @statistics3(%y3, %conv_bias, %sums, %batches) {kcert.stage = "statistics3"} : (memref<71368704xf32>, memref<128xf32>, memref<2163200xf32>, index) -> ()
    func.call @sigmoid_coefficients(%bias, %sigmoid_base, %sigmoid_linear, %sigmoid_quadratic, %c128) {kcert.stage = "sigmoid_coefficients"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @finish(%y0, %y1, %y2, %y3, %conv_bias, %sigmoid_base, %sigmoid_linear, %sigmoid_quadratic, %sums, %out, %rows, %scaled_rows_16641) {kcert.stage = "finish"} : (memref<71368704xf32>, memref<71368704xf32>, memref<71368704xf32>, memref<71368704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<2163200xf32>, memref<272646144xf32>, index, index) -> ()
    return
  }

  func.func @gather0(%x: memref<33554432xf32>, %x0: memref<36773888xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c4489 = arith.constant 4489 : index
    %c67 = arith.constant 67 : index
    %c262144 = arith.constant 262144 : index
    %c4096 = arith.constant 4096 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %ic = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c4489 : index
      %pos = arith.remui %pixel, %c4489 : index
      %h = arith.divui %pos, %c67 : index
      %w = arith.remui %pos, %c67 : index
      %shared_h_offset = arith.constant 63 : index
      %shared_h = arith.addi %h, %shared_h_offset : index
      %safe_h = arith.remui %shared_h, %c64 : index
      %shared_w_offset = arith.constant 63 : index
      %shared_w = arith.addi %w, %shared_w_offset : index
      %safe_w = arith.remui %shared_w, %c64 : index
      %image = arith.muli %batch, %c262144 : index
      %channel = arith.muli %ic, %c4096 : index
      %plane = arith.addi %image, %channel : index
      %row = arith.muli %safe_h, %c64 : index
      %row_base = arith.addi %plane, %row : index
      %addr = arith.addi %row_base, %safe_w : index
      %original = memref.load %x[%addr] : memref<33554432xf32>
      %shared_h_upper = arith.constant 65 : index
      %shared_hi_h = arith.cmpi ult, %h, %shared_h_upper : index
      %shared_lo_h = arith.cmpi uge, %h, %one : index
      %inside_h = arith.andi %shared_lo_h, %shared_hi_h : i1
      %shared_w_upper = arith.constant 65 : index
      %shared_hi_w = arith.cmpi ult, %w, %shared_w_upper : index
      %shared_lo_w = arith.cmpi uge, %w, %one : index
      %inside_w = arith.andi %shared_lo_w, %shared_hi_w : i1
      %inside = arith.andi %inside_h, %inside_w : i1
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %x0[%i] : memref<36773888xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack_weights(%w: memref<131072xf32>, %w0: memref<32768xf32>, %w1: memref<32768xf32>, %w2: memref<32768xf32>, %w3: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c128 = arith.constant 128 : index
    %c16 = arith.constant 16 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %kw = arith.remui %t, %c2 : index
      %hr = arith.divui %t, %c2 : index
      %kh = arith.remui %hr, %c2 : index
      %oc = arith.divui %hr, %c2 : index
      %kb_h = arith.muli %kh, %c2 : index
      %kb_w = arith.muli %kw, %c2 : index
      %cb = arith.muli %ic, %c128 : index
      %co = arith.addi %cb, %oc : index
      %base = arith.muli %co, %c16 : index
      %th00 = arith.addi %kb_h, %c3 : index
      %th0 = arith.remui %th00, %c4 : index
      %tw00 = arith.addi %kb_w, %c3 : index
      %tw0 = arith.remui %tw00, %c4 : index
      %hb0 = arith.muli %th0, %c4 : index
      %row0 = arith.addi %base, %hb0 : index
      %addr0 = arith.addi %row0, %tw0 : index
      %word0 = memref.load %w[%addr0] : memref<131072xf32>
      memref.store %word0, %w0[%i] : memref<32768xf32>
      %th01 = arith.addi %kb_h, %c3 : index
      %th1 = arith.remui %th01, %c4 : index
      %tw01 = arith.addi %kb_w, %c2 : index
      %tw1 = arith.remui %tw01, %c4 : index
      %hb1 = arith.muli %th1, %c4 : index
      %row1 = arith.addi %base, %hb1 : index
      %addr1 = arith.addi %row1, %tw1 : index
      %word1 = memref.load %w[%addr1] : memref<131072xf32>
      memref.store %word1, %w1[%i] : memref<32768xf32>
      %th02 = arith.addi %kb_h, %c2 : index
      %th2 = arith.remui %th02, %c4 : index
      %tw02 = arith.addi %kb_w, %c3 : index
      %tw2 = arith.remui %tw02, %c4 : index
      %hb2 = arith.muli %th2, %c4 : index
      %row2 = arith.addi %base, %hb2 : index
      %addr2 = arith.addi %row2, %tw2 : index
      %word2 = memref.load %w[%addr2] : memref<131072xf32>
      memref.store %word2, %w2[%i] : memref<32768xf32>
      %th03 = arith.addi %kb_h, %c2 : index
      %th3 = arith.remui %th03, %c4 : index
      %tw03 = arith.addi %kb_w, %c2 : index
      %tw3 = arith.remui %tw03, %c4 : index
      %hb3 = arith.muli %th3, %c4 : index
      %row3 = arith.addi %base, %hb3 : index
      %addr3 = arith.addi %row3, %tw3 : index
      %word3 = memref.load %w[%addr3] : memref<131072xf32>
      memref.store %word3, %w3[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<36773888xf32>, %weight: memref<32768xf32>, %output: memref<71368704xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 287296 : index
    %batch_stride = arith.constant 287296 : index
    %out_length = arith.constant 4356 : index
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
          %x = memref.load %input[%address] : memref<36773888xf32>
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
        memref.store %sum, %output[%out_index] : memref<71368704xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @statistics0(%input: memref<71368704xf32>, %conv_bias: memref<128xf32>, %sums: memref<2163200xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %plane = arith.constant 4225 : index
    %row_stride = arith.constant 540800 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %batches step %one {
      %base = arith.muli %r, %row_stride : index
      %stats_pitch = arith.constant 16900 : index
      %stats_offset = arith.constant 0 : index
      %stat_batch = arith.muli %r, %stats_pitch : index
      %stat_base = arith.addi %stat_batch, %stats_offset : index
      scf.for %column = %zero to %plane step %one {
        %column_base = arith.addi %base, %column : index
        %stat_index = arith.addi %stat_base, %column : index
        %phase_width = arith.constant 65 : index
        %phase_pitch = arith.constant 66 : index
        %phase_plane = arith.constant 4356 : index
        %phase_shift = arith.constant 0 : index
        %phase_h = arith.divui %column, %phase_width : index
        %phase_w = arith.remui %column, %phase_width : index
        %phase_hbase = arith.muli %phase_h, %phase_pitch : index
        %phase_position0 = arith.addi %phase_hbase, %phase_w : index
        %phase_position = arith.addi %phase_position0, %phase_shift : index
        %first_channel = arith.muli %r, %channels : index
        %maximum = arith.constant 1.0 : f32
        %sum = scf.for %k = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %channel = arith.addi %first_channel, %k : index
          %channel_base = arith.muli %channel, %phase_plane : index
          %index = arith.addi %channel_base, %phase_position : index
          %x = memref.load %input[%index] : memref<71368704xf32>
          %cb = memref.load %conv_bias[%k] : memref<128xf32>
          %v = arith.addf %x, %cb : f32
          %shifted = arith.subf %v, %maximum : f32
          %e = math.exp %shifted  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %next_sum = arith.addf %running_sum, %e : f32
          scf.yield %next_sum : f32
        } {kcert.id = "k"}
        %reciprocal_one = arith.constant 1.0 : f32
        %reciprocal = arith.divf %reciprocal_one, %sum {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        memref.store %reciprocal, %sums[%stat_index] : memref<2163200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @statistics1(%input: memref<71368704xf32>, %conv_bias: memref<128xf32>, %sums: memref<2163200xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %plane = arith.constant 4225 : index
    %row_stride = arith.constant 540800 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %batches step %one {
      %base = arith.muli %r, %row_stride : index
      %stats_pitch = arith.constant 16900 : index
      %stats_offset = arith.constant 4225 : index
      %stat_batch = arith.muli %r, %stats_pitch : index
      %stat_base = arith.addi %stat_batch, %stats_offset : index
      scf.for %column = %zero to %plane step %one {
        %column_base = arith.addi %base, %column : index
        %stat_index = arith.addi %stat_base, %column : index
        %phase_width = arith.constant 65 : index
        %phase_pitch = arith.constant 66 : index
        %phase_plane = arith.constant 4356 : index
        %phase_shift = arith.constant 1 : index
        %phase_h = arith.divui %column, %phase_width : index
        %phase_w = arith.remui %column, %phase_width : index
        %phase_hbase = arith.muli %phase_h, %phase_pitch : index
        %phase_position0 = arith.addi %phase_hbase, %phase_w : index
        %phase_position = arith.addi %phase_position0, %phase_shift : index
        %first_channel = arith.muli %r, %channels : index
        %maximum = arith.constant 1.0 : f32
        %sum = scf.for %k = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %channel = arith.addi %first_channel, %k : index
          %channel_base = arith.muli %channel, %phase_plane : index
          %index = arith.addi %channel_base, %phase_position : index
          %x = memref.load %input[%index] : memref<71368704xf32>
          %cb = memref.load %conv_bias[%k] : memref<128xf32>
          %v = arith.addf %x, %cb : f32
          %shifted = arith.subf %v, %maximum : f32
          %e = math.exp %shifted  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %next_sum = arith.addf %running_sum, %e : f32
          scf.yield %next_sum : f32
        } {kcert.id = "k"}
        %reciprocal_one = arith.constant 1.0 : f32
        %reciprocal = arith.divf %reciprocal_one, %sum {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        memref.store %reciprocal, %sums[%stat_index] : memref<2163200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @statistics2(%input: memref<71368704xf32>, %conv_bias: memref<128xf32>, %sums: memref<2163200xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %plane = arith.constant 4225 : index
    %row_stride = arith.constant 540800 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %batches step %one {
      %base = arith.muli %r, %row_stride : index
      %stats_pitch = arith.constant 16900 : index
      %stats_offset = arith.constant 8450 : index
      %stat_batch = arith.muli %r, %stats_pitch : index
      %stat_base = arith.addi %stat_batch, %stats_offset : index
      scf.for %column = %zero to %plane step %one {
        %column_base = arith.addi %base, %column : index
        %stat_index = arith.addi %stat_base, %column : index
        %phase_width = arith.constant 65 : index
        %phase_pitch = arith.constant 66 : index
        %phase_plane = arith.constant 4356 : index
        %phase_shift = arith.constant 66 : index
        %phase_h = arith.divui %column, %phase_width : index
        %phase_w = arith.remui %column, %phase_width : index
        %phase_hbase = arith.muli %phase_h, %phase_pitch : index
        %phase_position0 = arith.addi %phase_hbase, %phase_w : index
        %phase_position = arith.addi %phase_position0, %phase_shift : index
        %first_channel = arith.muli %r, %channels : index
        %maximum = arith.constant 1.0 : f32
        %sum = scf.for %k = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %channel = arith.addi %first_channel, %k : index
          %channel_base = arith.muli %channel, %phase_plane : index
          %index = arith.addi %channel_base, %phase_position : index
          %x = memref.load %input[%index] : memref<71368704xf32>
          %cb = memref.load %conv_bias[%k] : memref<128xf32>
          %v = arith.addf %x, %cb : f32
          %shifted = arith.subf %v, %maximum : f32
          %e = math.exp %shifted  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %next_sum = arith.addf %running_sum, %e : f32
          scf.yield %next_sum : f32
        } {kcert.id = "k"}
        %reciprocal_one = arith.constant 1.0 : f32
        %reciprocal = arith.divf %reciprocal_one, %sum {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        memref.store %reciprocal, %sums[%stat_index] : memref<2163200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @statistics3(%input: memref<71368704xf32>, %conv_bias: memref<128xf32>, %sums: memref<2163200xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %plane = arith.constant 4225 : index
    %row_stride = arith.constant 540800 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %batches step %one {
      %base = arith.muli %r, %row_stride : index
      %stats_pitch = arith.constant 16900 : index
      %stats_offset = arith.constant 12675 : index
      %stat_batch = arith.muli %r, %stats_pitch : index
      %stat_base = arith.addi %stat_batch, %stats_offset : index
      scf.for %column = %zero to %plane step %one {
        %column_base = arith.addi %base, %column : index
        %stat_index = arith.addi %stat_base, %column : index
        %phase_width = arith.constant 65 : index
        %phase_pitch = arith.constant 66 : index
        %phase_plane = arith.constant 4356 : index
        %phase_shift = arith.constant 67 : index
        %phase_h = arith.divui %column, %phase_width : index
        %phase_w = arith.remui %column, %phase_width : index
        %phase_hbase = arith.muli %phase_h, %phase_pitch : index
        %phase_position0 = arith.addi %phase_hbase, %phase_w : index
        %phase_position = arith.addi %phase_position0, %phase_shift : index
        %first_channel = arith.muli %r, %channels : index
        %maximum = arith.constant 1.0 : f32
        %sum = scf.for %k = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %channel = arith.addi %first_channel, %k : index
          %channel_base = arith.muli %channel, %phase_plane : index
          %index = arith.addi %channel_base, %phase_position : index
          %x = memref.load %input[%index] : memref<71368704xf32>
          %cb = memref.load %conv_bias[%k] : memref<128xf32>
          %v = arith.addf %x, %cb : f32
          %shifted = arith.subf %v, %maximum : f32
          %e = math.exp %shifted  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %next_sum = arith.addf %running_sum, %e : f32
          scf.yield %next_sum : f32
        } {kcert.id = "k"}
        %reciprocal_one = arith.constant 1.0 : f32
        %reciprocal = arith.divf %reciprocal_one, %sum {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        memref.store %reciprocal, %sums[%stat_index] : memref<2163200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @sigmoid_coefficients(%bias: memref<128xf32>, %sigmoid_base: memref<128xf32>, %sigmoid_linear: memref<128xf32>, %sigmoid_quadratic: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    scf.for %i = %zero to %count step %one {
      %bias_word = memref.load %bias[%i] : memref<128xf32>
      %negative = arith.mulf %bias_word, %fc0000000 : f32
      %exponential = math.exp %negative {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
      %denom = arith.addf %f3f800000, %exponential : f32
      %base = arith.divf %f3f800000, %denom {kcert.arithmetic = "fp32-div-hw/v1"} : f32
      %complement = arith.subf %f3f800000, %base : f32
      %twice = arith.mulf %base, %f40000000 : f32
      %linear = arith.mulf %twice, %complement : f32
      %curvature = arith.subf %f3f800000, %twice : f32
      %quadratic = arith.mulf %linear, %curvature : f32
      memref.store %base, %sigmoid_base[%i] : memref<128xf32>
      memref.store %linear, %sigmoid_linear[%i] : memref<128xf32>
      memref.store %quadratic, %sigmoid_quadratic[%i] : memref<128xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @finish(%y0: memref<71368704xf32>, %y1: memref<71368704xf32>, %y2: memref<71368704xf32>, %y3: memref<71368704xf32>, %conv_bias: memref<128xf32>, %sigmoid_base: memref<128xf32>, %sigmoid_linear: memref<128xf32>, %sigmoid_quadratic: memref<128xf32>, %sums: memref<2163200xf32>, %out: memref<272646144xf32>, %rows: index, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16641 = arith.constant 16641 : index
    %c128 = arith.constant 128 : index
    %c129 = arith.constant 129 : index
    %c2 = arith.constant 2 : index
    %c4356 = arith.constant 4356 : index
    %c66 = arith.constant 66 : index
    %c67 = arith.constant 67 : index
    %c4 = arith.constant 4 : index
    %c4225 = arith.constant 4225 : index
    %c65 = arith.constant 65 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %row = %zero to %rows step %one {
      %output_row = arith.muli %row, %c16641 : index
      scf.for %position = %zero to %c16641 step %one {
        %i = arith.addi %output_row, %position : index
        %batch = arith.divui %row, %c128 : index
        %channel = arith.remui %row, %c128 : index
        %h = arith.divui %position, %c129 : index
        %w = arith.remui %position, %c129 : index
        %qh = arith.divui %h, %c2 : index
        %qw = arith.divui %w, %c2 : index
        %rh = arith.remui %h, %c2 : index
        %rw = arith.remui %w, %c2 : index
        %even_h = arith.cmpi eq, %rh, %zero : index
        %even_w = arith.cmpi eq, %rw, %zero : index
        %h0 = arith.addi %rh, %one : index
        %w0 = arith.addi %rw, %one : index
        %pick_h0 = arith.remui %h0, %c2 : index
        %pick_w0 = arith.remui %w0, %c2 : index
        %channel_base = arith.muli %row, %c4356 : index
        %height_base = arith.muli %qh, %c66 : index
        %phase_row = arith.addi %channel_base, %height_base : index
        %phase_index = arith.addi %phase_row, %qw : index
        %value = scf.for %once = %zero to %one step %one iter_args(%old = %f00000000) -> (f32) {
          %chosen_height = scf.if %even_h -> (f32) {
            %chosen_width0 = scf.if %even_w -> (f32) {
              %phase_offset0 = arith.addi %phase_index, %zero : index
              %phase_word0 = memref.load %y0[%phase_offset0] : memref<71368704xf32>
              scf.yield %phase_word0 : f32
            } else {
              %phase_offset1 = arith.addi %phase_index, %one : index
              %phase_word1 = memref.load %y1[%phase_offset1] : memref<71368704xf32>
              scf.yield %phase_word1 : f32
            }
            scf.yield %chosen_width0 : f32
          } else {
            %chosen_width1 = scf.if %even_w -> (f32) {
              %phase_offset2 = arith.addi %phase_index, %c66 : index
              %phase_word2 = memref.load %y2[%phase_offset2] : memref<71368704xf32>
              scf.yield %phase_word2 : f32
            } else {
              %phase_offset3 = arith.addi %phase_index, %c67 : index
              %phase_word3 = memref.load %y3[%phase_offset3] : memref<71368704xf32>
              scf.yield %phase_word3 : f32
            }
            scf.yield %chosen_width1 : f32
          }
          scf.yield %chosen_height : f32
        } {kcert.id = "k"}
        %stats_batch = arith.muli %batch, %c4 : index
        %stats_hphase = arith.muli %rh, %c2 : index
        %stats_phase = arith.addi %stats_hphase, %rw : index
        %stats_plane = arith.addi %stats_batch, %stats_phase : index
        %stats_base = arith.muli %stats_plane, %c4225 : index
        %stats_row = arith.muli %qh, %c65 : index
        %stats_position = arith.addi %stats_row, %qw : index
        %stats_index = arith.addi %stats_base, %stats_position : index
        %maximum = arith.addf %f3f800000, %f00000000 : f32
        %total = memref.load %sums[%stats_index] : memref<2163200xf32>
        %cb = memref.load %conv_bias[%channel] : memref<128xf32>
        %biased = arith.addf %value, %cb : f32
        %shifted = arith.subf %biased, %maximum : f32
        %exp = math.exp %shifted  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %softmax = arith.mulf %exp, %total : f32
        %sigmoid_base_word = memref.load %sigmoid_base[%channel] : memref<128xf32>
        %sigmoid_linear_word = memref.load %sigmoid_linear[%channel] : memref<128xf32>
        %sigmoid_quadratic_word = memref.load %sigmoid_quadratic[%channel] : memref<128xf32>
        %sigmoid_slope = math.fma %sigmoid_quadratic_word, %softmax, %sigmoid_linear_word : f32
        %sigmoid = math.fma %sigmoid_slope, %softmax, %sigmoid_base_word : f32
        memref.store %sigmoid, %out[%i] : memref<272646144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
