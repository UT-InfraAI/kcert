module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<4608xf32>, %bias: memref<64xf32>, %out: memref<130056192xf32>, %rows: index) {
    func.call @conv2d(%x, %w, %bias, %out, %rows) {kcert.stage = "fused_conv_epilogue"} : (memref<16777216xf32>, memref<4608xf32>, memref<64xf32>, memref<130056192xf32>, index) -> ()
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
    %ep_divisor = arith.constant 2.0 : f32
    %ep_slope = arith.constant 0x3C23D70A : f32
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
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_value = memref.load %bias[%channel] : memref<64xf32>
        %ep_bias = arith.addf %sum, %bias_value : f32
        %ep_div = arith.divf %ep_bias, %ep_divisor : f32
        %ep_pos = arith.cmpf ogt, %ep_div, %zero_float : f32
        %ep_neg = arith.mulf %ep_div, %ep_slope : f32
        %ep_out = arith.select %ep_pos, %ep_div, %ep_neg : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %ep_out, %output[%out_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
