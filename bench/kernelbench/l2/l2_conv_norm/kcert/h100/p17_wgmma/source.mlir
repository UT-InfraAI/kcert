module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<73728xf32>, %out: memref<260112384xf32>, %rows: index, %pixels: index) {
    %c1152 = arith.constant 1152 : index
    %c15876 = arith.constant 15876 : index
    %scaled_rows_15876 = arith.muli %rows, %c15876 : index
    %nhwc = memref.alloc() : memref<134217728xf32>
    %krsc = memref.alloc() : memref<73728xf32>
    %y = memref.alloc() : memref<260112384xf32>
    %s1 = memref.alloc() : memref<2064384xf32>
    %s2 = memref.alloc() : memref<2064384xf32>
    %mean = memref.alloc() : memref<16384xf32>
    %denom = memref.alloc() : memref<16384xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @to_nhwc_0(%w, %krsc, %c1152) {kcert.stage = "weight"} : (memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @conv2d(%nhwc, %krsc, %y, %rows) {kcert.stage = "conv"} : (memref<134217728xf32>, memref<73728xf32>, memref<260112384xf32>, index) -> ()
    func.call @moments(%y, %s1, %s2, %rows) {kcert.stage = "moments"} : (memref<260112384xf32>, memref<2064384xf32>, memref<2064384xf32>, index) -> ()
    func.call @stats(%y, %s1, %s2, %mean, %denom, %rows) {kcert.stage = "stats"} : (memref<260112384xf32>, memref<2064384xf32>, memref<2064384xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @out(%y, %mean, %denom, %out, %scaled_rows_15876) {kcert.stage = "out"} : (memref<260112384xf32>, memref<16384xf32>, memref<16384xf32>, memref<260112384xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<134217728xf32>, %nhwc: memref<134217728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 16384 : index
    %bstride = arith.constant 1048576 : index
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
          %x = memref.load %input[%addr] : memref<134217728xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<73728xf32>, %nhwc: memref<73728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 9 : index
    %bstride = arith.constant 576 : index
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
          %x = memref.load %input[%addr] : memref<73728xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<73728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<134217728xf32>, %weight: memref<73728xf32>, %output: memref<260112384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 126 : index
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
          %x = memref.load %input[%address] : memref<134217728xf32>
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
          %next = math.fma %wr, %xr, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<260112384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @moments(%x: memref<260112384xf32>, %s1: memref<2064384xf32>, %s2: memref<2064384xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 126 : index
    %count = arith.constant 126 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 15876 : index
    %shift_stride = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %shift_index = arith.muli %g, %shift_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %shift = memref.load %x[%shift_index] : memref<260112384xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<260112384xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<2064384xf32>
        memref.store %u2, %s2[%out_index] : memref<2064384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%x: memref<260112384xf32>, %t1: memref<2064384xf32>, %t2: memref<2064384xf32>, %mean: memref<16384xf32>, %denom: memref<16384xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 126 : index
    %shift_stride = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 15876.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %shift = memref.load %x[%shift_index] : memref<260112384xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<2064384xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<2064384xf32>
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
        memref.store %average, %mean[%out_index] : memref<16384xf32>
        memref.store %root, %denom[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<260112384xf32>, %mean: memref<16384xf32>, %denom: memref<16384xf32>, %out: memref<260112384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %row1 = arith.divui %i, %c15876 : index
      %v = memref.load %y[%i] : memref<260112384xf32>
      %m = memref.load %mean[%row1] : memref<16384xf32>
      %s = memref.load %denom[%row1] : memref<16384xf32>
      %d = arith.subf %v, %m : f32
      %nv = arith.divf %d, %s : f32
      %result = arith.divf %nv, %f40000000 : f32
      memref.store %result, %out[%i] : memref<260112384xf32>
    } {kcert.id = "elem"}
    return
  }
}
