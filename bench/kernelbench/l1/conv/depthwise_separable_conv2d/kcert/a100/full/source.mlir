module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<268435456xf32>, %dw_weight: memref<576xf32>, %pw_weight: memref<8192xf32>, %out: memref<536870912xf32>, %planes: index, %rows: index) {
    %mid = memref.alloc() : memref<268435456xf32>
    func.call @depthwise_conv2d(%x, %dw_weight, %mid, %planes) {kcert.stage = "depthwise"} : (memref<268435456xf32>, memref<576xf32>, memref<268435456xf32>, index) -> ()
    func.call @conv1d(%mid, %pw_weight, %out, %rows) {kcert.stage = "pointwise"} : (memref<268435456xf32>, memref<8192xf32>, memref<536870912xf32>, index) -> ()
    return
  }

  func.func @depthwise_conv2d(%input: memref<268435456xf32>, %weight: memref<576xf32>, %output: memref<268435456xf32>, %planes: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %height = arith.constant 512 : index
    %width = arith.constant 512 : index
    %height_less_one = arith.constant 511 : index
    %width_less_one = arith.constant 511 : index
    %plane = arith.constant 262144 : index
    %taps = arith.constant 9 : index
    %kernel_width = arith.constant 3 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %p = %zero to %planes step %one {
      %base = arith.muli %p, %plane : index
      %channel = arith.remui %p, %channels : index
      %weight_base = arith.muli %channel, %taps : index
      scf.for %position = %zero to %plane step %one {
        %sum = scf.for %tap = %zero to %taps step %one iter_args(%acc = %zero_float) -> (f32) {
          %out_h = arith.divui %position, %width : index
          %out_w = arith.remui %position, %width : index
          %kh = arith.divui %tap, %kernel_width : index
          %kw = arith.remui %tap, %kernel_width : index
          %padded_row = arith.addi %out_h, %kh : index
          %padded_column = arith.addi %out_w, %kw : index
          %row_low = arith.cmpi uge, %padded_row, %one : index
          %row_high = arith.cmpi ule, %padded_row, %height : index
          %row_inside = arith.andi %row_low, %row_high : i1
          %column_low = arith.cmpi uge, %padded_column, %one : index
          %column_high = arith.cmpi ule, %padded_column, %width : index
          %column_inside = arith.andi %column_low, %column_high : i1
          %inside = arith.andi %row_inside, %column_inside : i1
          %row_shifted = arith.addi %padded_row, %height_less_one : index
          %column_shifted = arith.addi %padded_column, %width_less_one : index
          %row = arith.remui %row_shifted, %height : index
          %column = arith.remui %column_shifted, %width : index
          %row_base = arith.muli %row, %width : index
          %local = arith.addi %row_base, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<268435456xf32>
          %weight_index = arith.addi %weight_base, %tap : index
          %w = memref.load %weight[%weight_index] : memref<576xf32>
          %product = math.fma %w, %x, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %base, %position : index
        memref.store %sum, %output[%out_index] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv1d(%input: memref<268435456xf32>, %weight: memref<8192xf32>, %output: memref<536870912xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %length = arith.constant 262144 : index
    %batch_stride = arith.constant 16777216 : index
    %out_length = arith.constant 262144 : index
    %terms = arith.constant 64 : index
    %kernel_width = arith.constant 1 : index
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
          %ic = arith.divui %t, %kernel_width : index
          %tap = arith.remui %t, %kernel_width : index
          %row = arith.muli %ic, %length : index
          %column = arith.addi %position, %tap : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<268435456xf32>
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
        memref.store %sum, %output[%out_index] : memref<536870912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
