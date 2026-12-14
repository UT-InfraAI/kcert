module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<4608xf32>, %bias: memref<64xf32>, %out: memref<130056192xf32>, %rows: index) {
    func.call @conv2d(%x, %w, %bias, %out, %rows) {kcert.stage = "direct_tf32_conv_epilogue"} : (memref<16777216xf32>, memref<4608xf32>, memref<64xf32>, memref<130056192xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<16777216xf32>, %weight: memref<4608xf32>, %bias: memref<64xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 131072 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 128 : index
    %zero_float = arith.constant 0.0 : f32
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %ep_three = arith.constant 0x40400000 : f32
    %ep_sixth = arith.constant 0x3E2AAAAB : f32
    %ep_upper = arith.constant 0x40C00000 : f32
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
          %x = memref.load %input[%address] : memref<16777216xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4608xf32>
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
        %bias_value = memref.load %bias[%channel] : memref<64xf32>
        %biased = arith.addf %sum, %bias_value : f32
        %h0 = arith.addf %biased, %ep_three : f32
        %h1 = arith.cmpf ogt, %zero_float, %h0 : f32
        %h2 = arith.select %h1, %zero_float, %h0 : f32
        %h3 = arith.cmpf ogt, %h2, %ep_upper : f32
        %h4 = arith.select %h3, %ep_upper, %h2 : f32
        %h5 = arith.mulf %biased, %h4 : f32
        %h6 = arith.mulf %h5, %ep_sixth : f32
        %h7 = arith.cmpf ole, %h6, %zero_float : f32
        %h8 = arith.select %h7, %zero_float, %h6 : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %h8, %output[%out_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
