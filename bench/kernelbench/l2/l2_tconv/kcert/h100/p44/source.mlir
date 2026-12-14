module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<73728xf32>, %b0: memref<128xf32>, %out: memref<2048xf32>, %rows: index, %weight_rows: index, %batches: index) {
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %c16 = arith.constant 16 : index
    %scaled_weight_rows_16 = arith.muli %weight_rows, %c16 : index
    %partial = memref.alloc() : memref<524288xf32>
    %S = memref.alloc() : memref<4096xf32>
    %coeff = memref.alloc() : memref<32768xf32>
    %dot = memref.alloc() : memref<2048xf32>
    func.call @mean44_partial(%x, %partial, %rows) {kcert.stage = "partial"} : (memref<16777216xf32>, memref<524288xf32>, index) -> ()
    func.call @mean44_total(%partial, %S, %rows) {kcert.stage = "total"} : (memref<524288xf32>, memref<4096xf32>, index) -> ()
    func.call @mean44_coefficients(%w, %coeff, %weight_rows) {kcert.stage = "coefficients"} : (memref<73728xf32>, memref<32768xf32>, index) -> ()
    func.call @mean44_dot(%S, %coeff, %dot, %batches, %c128, %c256) {kcert.stage = "dot"} : (memref<4096xf32>, memref<32768xf32>, memref<2048xf32>, index, index, index) -> ()
    func.call @mean44_finish(%dot, %b0, %out, %scaled_weight_rows_16) {kcert.stage = "finish"} : (memref<2048xf32>, memref<128xf32>, memref<2048xf32>, index) -> ()
    return
  }

  func.func @mean44_partial(%x: memref<16777216xf32>, %output: memref<524288xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %ic = arith.constant 64 : index
    %groups = arith.constant 256 : index
    %columns = arith.constant 128 : index
    %terms = arith.constant 128 : index
    %plane = arith.constant 16384 : index
    %input_words = arith.constant 16777216 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %groups : index
      %which0 = arith.remui %r, %groups : index
      %which = arith.divui %which0, %ic : index
      %channel = arith.remui %r, %ic : index
      %br = arith.muli %batch, %ic : index
      %input_row = arith.addi %br, %channel : index
      %base = arith.muli %input_row, %plane : index
      %out_base = arith.muli %r, %columns : index
      %case1 = arith.cmpi eq, %which, %one : index
      %case2 = arith.cmpi eq, %which, %two : index
      %case3 = arith.cmpi eq, %which, %three : index
      %first_h = arith.ori %case1, %case3 : i1
      %first_w = arith.ori %case2, %case3 : i1
      scf.for %column = %zero to %columns step %one {
        %is_w0 = arith.cmpi eq, %column, %zero : index
        %always = arith.constant true
        %take_w = arith.select %first_w, %is_w0, %always : i1
        %folded = scf.for %h = %zero to %terms step %one iter_args(%acc = %initial) -> (f32) {
          %is_h0 = arith.cmpi eq, %h, %zero : index
          %take_h = arith.select %first_h, %is_h0, %always : i1
          %take = arith.andi %take_h, %take_w : i1
          %hpart = arith.muli %h, %columns : index
          %ij = arith.addi %hpart, %column : index
          %ix = arith.addi %base, %ij : index
          %bounded = arith.remui %ix, %input_words : index
          %value = memref.load %x[%bounded] : memref<16777216xf32>
          %term = arith.select %take, %value, %initial : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oi = arith.addi %out_base, %column : index
        memref.store %folded, %output[%oi] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean44_total(%input: memref<524288xf32>, %output: memref<4096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 128 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 128 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<524288xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean44_coefficients(%w: memref<73728xf32>, %output: memref<32768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %ic = arith.constant 64 : index
    %oc = arith.constant 128 : index
    %columns = arith.constant 256 : index
    %terms = arith.constant 9 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %which = arith.divui %column, %ic : index
        %channel = arith.remui %column, %ic : index
        %wr = arith.muli %channel, %oc : index
        %wc = arith.addi %wr, %r : index
        %base = arith.muli %wc, %terms : index
        %case1 = arith.cmpi eq, %which, %one : index
        %case2 = arith.cmpi eq, %which, %two : index
        %case3 = arith.cmpi eq, %which, %three : index
        %first_h = arith.ori %case1, %case3 : i1
        %first_w = arith.ori %case2, %case3 : i1
        %negative = arith.ori %case1, %case2 : i1
        %always = arith.constant true
        %folded = scf.for %h = %zero to %terms step %one iter_args(%acc = %initial) -> (f32) {
          %kh = arith.divui %h, %three : index
          %kw = arith.remui %h, %three : index
          %is_h0 = arith.cmpi eq, %kh, %zero : index
          %is_w0 = arith.cmpi eq, %kw, %zero : index
          %take_h = arith.select %first_h, %is_h0, %always : i1
          %take_w = arith.select %first_w, %is_w0, %always : i1
          %take = arith.andi %take_h, %take_w : i1
          %wi = arith.addi %base, %h : index
          %value = memref.load %w[%wi] : memref<73728xf32>
          %term = arith.select %take, %value, %initial : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %neg = arith.subf %initial, %folded : f32
        %signed = arith.select %negative, %neg, %folded : f32
        %oi = arith.addi %out_base, %column : index
        memref.store %signed, %output[%oi] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean44_dot(%a: memref<4096xf32>, %b: memref<32768xf32>, %c: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 256 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<4096xf32>
          %bv = memref.load %b[%b_index] : memref<32768xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean44_finish(%y: memref<2048xf32>, %b0: memref<128xf32>, %output: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_plane = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %c_divisor = arith.constant 65536.0 : f32
    %c_half = arith.constant 0.5 : f32
    %c_identity = arith.constant 1.0 : f32
    scf.for %i = %zero to %count step %one {
      %plane = arith.divui %i, %out_plane : index
      %channel = arith.remui %plane, %channels : index
      %y0 = memref.load %y[%i] : memref<2048xf32>
      %b0_value = memref.load %b0[%channel] : memref<128xf32>
      %q = arith.divf %y0, %c_divisor : f32
      %b = arith.addf %q, %b0_value : f32
      %s = arith.mulf %b, %c_half : f32
      %o = arith.divf %s, %c_identity : f32
      memref.store %o, %output[%i] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }
}
