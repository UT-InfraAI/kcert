module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<1024000xf32>, %conv_bias: memref<128xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %packed_x0: memref<52428800xf32>, %packed_w0: memref<512000xf32>, %packed_x1: memref<52428800xf32>, %packed_w1: memref<512000xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %out: memref<2048xf32>, %rows: index, %covered: index, %groups: index, %out_rows: index, %pixels: index) {
    %c1280 = arith.constant 1280 : index
    %c250 = arith.constant 250 : index
    %c1296 = arith.constant 1296 : index
    %scaled_rows_1280 = arith.muli %rows, %c1280 : index
    %scaled_out_rows_250 = arith.muli %out_rows, %c250 : index
    %scaled_rows_1296 = arith.muli %rows, %c1296 : index
    %ndhwc = memref.alloc() : memref<16777216xf32>
    %packed_y0 = memref.alloc() : memref<53084160xf32>
    %packed_y1 = memref.alloc() : memref<53084160xf32>
    %z = memref.alloc() : memref<53084160xf32>
    %row_shift = memref.alloc() : memref<2048xf32>
    %s1 = memref.alloc() : memref<1474560xf32>
    %s2 = memref.alloc() : memref<1474560xf32>
    %c1 = memref.alloc() : memref<73728xf32>
    %c2 = memref.alloc() : memref<73728xf32>
    %d1 = memref.alloc() : memref<4608xf32>
    %d2 = memref.alloc() : memref<4608xf32>
    %mean = memref.alloc() : memref<128xf32>
    %denom = memref.alloc() : memref<128xf32>
    func.call @to_nhwc(%x, %ndhwc, %pixels) {kcert.stage = "transpose"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @pack_x0(%ndhwc, %packed_x0, %scaled_rows_1280) {kcert.stage = "pack_x0"} : (memref<16777216xf32>, memref<52428800xf32>, index) -> ()
    func.call @pack_w0(%w, %packed_w0, %scaled_out_rows_250) {kcert.stage = "pack_w0"} : (memref<1024000xf32>, memref<512000xf32>, index) -> ()
    func.call @conv2d(%packed_x0, %packed_w0, %packed_y0, %rows) {kcert.stage = "conv0"} : (memref<52428800xf32>, memref<512000xf32>, memref<53084160xf32>, index) -> ()
    func.call @pack_x1(%ndhwc, %packed_x1, %scaled_rows_1280) {kcert.stage = "pack_x1"} : (memref<16777216xf32>, memref<52428800xf32>, index) -> ()
    func.call @pack_w1(%w, %packed_w1, %scaled_out_rows_250) {kcert.stage = "pack_w1"} : (memref<1024000xf32>, memref<512000xf32>, index) -> ()
    func.call @conv2d(%packed_x1, %packed_w1, %packed_y1, %rows) {kcert.stage = "conv1"} : (memref<52428800xf32>, memref<512000xf32>, memref<53084160xf32>, index) -> ()
    func.call @unpack(%packed_y0, %packed_y1, %conv_bias, %z, %scaled_rows_1296) {kcert.stage = "unpack"} : (memref<53084160xf32>, memref<53084160xf32>, memref<128xf32>, memref<53084160xf32>, index) -> ()
    func.call @shift(%z, %row_shift, %covered) {kcert.stage = "shift"} : (memref<53084160xf32>, memref<2048xf32>, index) -> ()
    func.call @moments(%z, %row_shift, %s1, %s2, %covered) {kcert.stage = "moments"} : (memref<53084160xf32>, memref<2048xf32>, memref<1474560xf32>, memref<1474560xf32>, index) -> ()
    func.call @depth(%s1, %s2, %c1, %c2, %covered) {kcert.stage = "depth"} : (memref<1474560xf32>, memref<1474560xf32>, memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @batch(%c1, %c2, %d1, %d2, %groups) {kcert.stage = "batch"} : (memref<73728xf32>, memref<73728xf32>, memref<4608xf32>, memref<4608xf32>, index) -> ()
    func.call @stats(%z, %d1, %d2, %rm, %rv, %mean, %denom, %new_rm, %new_rv, %groups) {kcert.stage = "stats"} : (memref<53084160xf32>, memref<4608xf32>, memref<4608xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @channel_mean(%c1, %gamma, %beta, %mean, %denom, %row_shift, %out, %out_rows) {kcert.stage = "out"} : (memref<73728xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<16777216xf32>, %nhwc: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 16384 : index
    %bstride = arith.constant 1048576 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %fz = arith.constant 0.0 : f32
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
          %x = memref.load %input[%addr] : memref<16777216xf32>
          scf.yield %x : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pack_x0(%ndhwc: memref<16777216xf32>, %packed_x0: memref<52428800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c1024 = arith.constant 1024 : index
    %c20 = arith.constant 20 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %slot = arith.remui %i, %c160 : index
      %pixel = arith.divui %i, %c160 : index
      %pixel_in_plane = arith.remui %pixel, %c1024 : index
      %image = arith.divui %pixel, %c1024 : index
      %batch = arith.divui %image, %c20 : index
      %od = arith.remui %image, %c20 : index
      %tap = arith.divui %slot, %c32 : index
      %ic = arith.remui %slot, %c32 : index
      %depth = arith.addi %od, %tap : index
      %lower = arith.cmpi uge, %depth, %c4 : index
      %upper = arith.cmpi ult, %depth, %c20 : index
      %present = arith.andi %lower, %upper : i1
      %wrapped_base = arith.addi %depth, %c12 : index
      %id = arith.remui %wrapped_base, %c16 : index
      %base = arith.muli %batch, %c16 : index
      %input_plane = arith.addi %base, %id : index
      %input_base = arith.muli %input_plane, %c1024 : index
      %input_pixel = arith.addi %input_base, %pixel_in_plane : index
      %input_word = arith.muli %input_pixel, %c64 : index
      %channel = arith.addi %ic, %zero : index
      %address = arith.addi %input_word, %channel : index
      %word = memref.load %ndhwc[%address] : memref<16777216xf32>
      %selected = arith.select %present, %word, %f00000000 : f32
      memref.store %selected, %packed_x0[%i] : memref<52428800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack_w0(%w: memref<1024000xf32>, %packed_w0: memref<512000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4000 = arith.constant 4000 : index
    %c160 = arith.constant 160 : index
    %c32 = arith.constant 32 : index
    %c25 = arith.constant 25 : index
    %c124 = arith.constant 124 : index
    %c125 = arith.constant 125 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %oc = arith.divui %i, %c4000 : index
      %term = arith.remui %i, %c4000 : index
      %tap_hw = arith.divui %term, %c160 : index
      %packed = arith.remui %term, %c160 : index
      %tap_d = arith.divui %packed, %c32 : index
      %local_ic = arith.remui %packed, %c32 : index
      %ic = arith.addi %local_ic, %zero : index
      %tap_base = arith.muli %tap_d, %c25 : index
      %tap = arith.addi %tap_base, %tap_hw : index
      %tap1 = arith.addi %tap, %one : index
      %reverse_product = arith.muli %tap1, %c124 : index
      %flipped = arith.remui %reverse_product, %c125 : index
      %weight_row = arith.muli %ic, %c128 : index
      %weight_channel = arith.addi %weight_row, %oc : index
      %weight_base = arith.muli %weight_channel, %c125 : index
      %address = arith.addi %weight_base, %flipped : index
      %word = memref.load %w[%address] : memref<1024000xf32>
      memref.store %word, %packed_w0[%i] : memref<512000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<52428800xf32>, %weight: memref<512000xf32>, %output: memref<53084160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 163840 : index
    %batch_stride = arith.constant 163840 : index
    %out_length = arith.constant 1296 : index
    %terms = arith.constant 4000 : index
    %taps = arith.constant 4000 : index
    %kernel_w = arith.constant 800 : index
    %out_w = arith.constant 36 : index
    %stride_h = arith.constant 5120 : index
    %step_w = arith.constant 160 : index
    %pad_h = arith.constant 4 : index
    %limit_h = arith.constant 35 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 28 : index
    %pad_w = arith.constant 640 : index
    %limit_w = arith.constant 5759 : index
    %extent_w = arith.constant 5120 : index
    %shift_w = arith.constant 4480 : index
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
          %x = memref.load %input[%address] : memref<52428800xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<512000xf32>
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
        memref.store %sum, %output[%out_index] : memref<53084160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pack_x1(%ndhwc: memref<16777216xf32>, %packed_x1: memref<52428800xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c1024 = arith.constant 1024 : index
    %c20 = arith.constant 20 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %c12 = arith.constant 12 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %slot = arith.remui %i, %c160 : index
      %pixel = arith.divui %i, %c160 : index
      %pixel_in_plane = arith.remui %pixel, %c1024 : index
      %image = arith.divui %pixel, %c1024 : index
      %batch = arith.divui %image, %c20 : index
      %od = arith.remui %image, %c20 : index
      %tap = arith.divui %slot, %c32 : index
      %ic = arith.remui %slot, %c32 : index
      %depth = arith.addi %od, %tap : index
      %lower = arith.cmpi uge, %depth, %c4 : index
      %upper = arith.cmpi ult, %depth, %c20 : index
      %present = arith.andi %lower, %upper : i1
      %wrapped_base = arith.addi %depth, %c12 : index
      %id = arith.remui %wrapped_base, %c16 : index
      %base = arith.muli %batch, %c16 : index
      %input_plane = arith.addi %base, %id : index
      %input_base = arith.muli %input_plane, %c1024 : index
      %input_pixel = arith.addi %input_base, %pixel_in_plane : index
      %input_word = arith.muli %input_pixel, %c64 : index
      %channel = arith.addi %ic, %c32 : index
      %address = arith.addi %input_word, %channel : index
      %word = memref.load %ndhwc[%address] : memref<16777216xf32>
      %selected = arith.select %present, %word, %f00000000 : f32
      memref.store %selected, %packed_x1[%i] : memref<52428800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack_w1(%w: memref<1024000xf32>, %packed_w1: memref<512000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4000 = arith.constant 4000 : index
    %c160 = arith.constant 160 : index
    %c32 = arith.constant 32 : index
    %c25 = arith.constant 25 : index
    %c124 = arith.constant 124 : index
    %c125 = arith.constant 125 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %oc = arith.divui %i, %c4000 : index
      %term = arith.remui %i, %c4000 : index
      %tap_hw = arith.divui %term, %c160 : index
      %packed = arith.remui %term, %c160 : index
      %tap_d = arith.divui %packed, %c32 : index
      %local_ic = arith.remui %packed, %c32 : index
      %ic = arith.addi %local_ic, %c32 : index
      %tap_base = arith.muli %tap_d, %c25 : index
      %tap = arith.addi %tap_base, %tap_hw : index
      %tap1 = arith.addi %tap, %one : index
      %reverse_product = arith.muli %tap1, %c124 : index
      %flipped = arith.remui %reverse_product, %c125 : index
      %weight_row = arith.muli %ic, %c128 : index
      %weight_channel = arith.addi %weight_row, %oc : index
      %weight_base = arith.muli %weight_channel, %c125 : index
      %address = arith.addi %weight_base, %flipped : index
      %word = memref.load %w[%address] : memref<1024000xf32>
      memref.store %word, %packed_w1[%i] : memref<512000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @unpack(%packed_y0: memref<53084160xf32>, %packed_y1: memref<53084160xf32>, %conv_bias: memref<128xf32>, %z: memref<53084160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1296 = arith.constant 1296 : index
    %c20 = arith.constant 20 : index
    %c128 = arith.constant 128 : index
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane = arith.divui %i, %c1296 : index
      %position = arith.remui %i, %c1296 : index
      %depth = arith.remui %plane, %c20 : index
      %row = arith.divui %plane, %c20 : index
      %channel = arith.remui %row, %c128 : index
      %batch = arith.divui %row, %c128 : index
      %image_base = arith.muli %batch, %c20 : index
      %image = arith.addi %image_base, %depth : index
      %packed_base = arith.muli %image, %c128 : index
      %packed_row = arith.addi %packed_base, %channel : index
      %packed_pos = arith.muli %packed_row, %c1296 : index
      %address = arith.addi %packed_pos, %position : index
      %total0 = memref.load %packed_y0[%address] : memref<53084160xf32>
      %partial1 = memref.load %packed_y1[%address] : memref<53084160xf32>
      %total1 = arith.addf %total0, %partial1 : f32
      %bias = memref.load %conv_bias[%channel] : memref<128xf32>
      %biased = arith.addf %total1, %bias : f32
      %scaled = arith.mulf %biased, %f40000000 : f32
      memref.store %scaled, %z[%i] : memref<53084160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @shift(%z: memref<53084160xf32>, %row_shift: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c25920 = arith.constant 25920 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %c128 : index
      %first = arith.muli %channel, %c25920 : index
      %s = memref.load %z[%first] : memref<53084160xf32>
      memref.store %s, %row_shift[%i] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @moments(%x: memref<53084160xf32>, %shift_k: memref<2048xf32>, %s1: memref<1474560xf32>, %s2: memref<1474560xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 720 : index
    %count = arith.constant 36 : index
    %pitch = arith.constant 36 : index
    %group_stride = arith.constant 25920 : index
    %oinner0 = arith.constant 36 : index
    %ostride0 = arith.constant 1296 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<53084160xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1474560xf32>
        memref.store %u2, %s2[%out_index] : memref<1474560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depth(%t1: memref<1474560xf32>, %t2: memref<1474560xf32>, %s1: memref<73728xf32>, %s2: memref<73728xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 36 : index
    %count = arith.constant 20 : index
    %pitch = arith.constant 36 : index
    %group_stride = arith.constant 720 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<1474560xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1474560xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<73728xf32>
        memref.store %u2, %s2[%out_index] : memref<73728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @batch(%t1: memref<73728xf32>, %t2: memref<73728xf32>, %s1: memref<4608xf32>, %s2: memref<4608xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 36 : index
    %count = arith.constant 16 : index
    %pitch = arith.constant 4608 : index
    %group_stride = arith.constant 36 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<73728xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<73728xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<4608xf32>
        memref.store %u2, %s2[%out_index] : memref<4608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%x: memref<53084160xf32>, %t1: memref<4608xf32>, %t2: memref<4608xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 36 : index
    %shift_stride = arith.constant 25920 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 414720.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %degrees = arith.constant 414719.0 : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %shift = memref.load %x[%shift_index] : memref<53084160xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<4608xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<4608xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u1, %count_f : f32
        %second = arith.divf %u2, %count_f : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %initial : f32
        %variance = arith.select %nonpositive, %initial, %raw : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %average = arith.addf %shift, %m1 : f32
        %out_index = arith.addi %g, %slot : index
        %old_mean = memref.load %rm[%out_index] : memref<128xf32>
        %old_var = memref.load %rv[%out_index] : memref<128xf32>
        %kept_mean = arith.mulf %old_mean, %keep : f32
        %moved_mean = arith.mulf %average, %momentum : f32
        %updated_mean = arith.addf %kept_mean, %moved_mean : f32
        %total = arith.mulf %variance, %count_f : f32
        %unbiased = arith.divf %total, %degrees : f32
        %kept_var = arith.mulf %old_var, %keep : f32
        %moved_var = arith.mulf %unbiased, %momentum : f32
        %updated_var = arith.addf %kept_var, %moved_var : f32
        memref.store %average, %mean[%out_index] : memref<128xf32>
        memref.store %root, %denom[%out_index] : memref<128xf32>
        memref.store %updated_mean, %new_rm[%out_index] : memref<128xf32>
        memref.store %updated_var, %new_rv[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_mean(%input: memref<73728xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %shift: memref<2048xf32>, %output: memref<2048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 36 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 36 : index
    %channels = arith.constant 128 : index
    %slice_div = arith.constant 1 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 25920.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      %channel = arith.remui %r, %channels : index
      %slice = arith.divui %r, %slice_div : index
      scf.for %column = %zero to %columns step %one {
        %gamma_value = memref.load %gamma[%channel] : memref<128xf32>
        %beta_value = memref.load %beta[%channel] : memref<128xf32>
        %mean_value = memref.load %mean[%channel] : memref<128xf32>
        %denom_value = memref.load %denom[%channel] : memref<128xf32>
        %shift_value = memref.load %shift[%slice] : memref<2048xf32>
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<73728xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %post0 = arith.addf %averaged, %shift_value : f32
        %post1 = arith.subf %post0, %mean_value : f32
        %post2 = arith.divf %post1, %denom_value : f32
        %post3 = arith.mulf %post2, %gamma_value : f32
        %post4 = arith.addf %post3, %beta_value : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %post4, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
