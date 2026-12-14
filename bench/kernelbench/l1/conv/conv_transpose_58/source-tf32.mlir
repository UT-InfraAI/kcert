module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @conv_transpose3d(%input: memref<8xf32>, %weight: memref<420xf32>, %output: memref<480xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %out_channels = arith.constant 2 : index
      %plane = arith.constant 2 : index
      %batch_stride = arith.constant 4 : index
      %out_length = arith.constant 120 : index
      %terms = arith.constant 210 : index
      %taps = arith.constant 105 : index
      %kernel_h = arith.constant 5 : index
      %kernel_w = arith.constant 7 : index
      %out_h = arith.constant 5 : index
      %out_w = arith.constant 8 : index
      %stride_d = arith.constant 2 : index
      %stride_h = arith.constant 2 : index
      %pad_d = arith.constant 2 : index
      %limit_d = arith.constant 2 : index
      %extent_d = arith.constant 1 : index
      %shift_d = arith.constant 0 : index
      %pad_h = arith.constant 4 : index
      %limit_h = arith.constant 4 : index
      %extent_h = arith.constant 1 : index
      %shift_h = arith.constant 0 : index
      %pad_w = arith.constant 6 : index
      %limit_w = arith.constant 7 : index
      %extent_w = arith.constant 2 : index
      %shift_w = arith.constant 0 : index
      %last_tap = arith.constant 104 : index
      %weight_stride = arith.constant 210 : index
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
        %weight_base = arith.muli %channel, %taps : index
        %out_base = arith.muli %r, %out_length : index
        scf.for %position = %zero to %out_length step %one {
          %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
            %ic = arith.divui %t, %taps : index
            %tap = arith.remui %t, %taps : index
            %row = arith.muli %ic, %plane : index
            %kw = arith.remui %tap, %kernel_w : index
            %kw_rest = arith.divui %tap, %kernel_w : index
            %kh = arith.remui %kw_rest, %kernel_h : index
            %kd = arith.divui %kw_rest, %kernel_h : index
            %ow = arith.remui %position, %out_w : index
            %ow_rest = arith.divui %position, %out_w : index
            %oh = arith.remui %ow_rest, %out_h : index
            %od = arith.divui %ow_rest, %out_h : index
            %padded_d = arith.addi %od, %kd : index
            %low_d = arith.cmpi uge, %padded_d, %pad_d : index
            %high_d = arith.cmpi ule, %padded_d, %limit_d : index
            %inside_d = arith.andi %low_d, %high_d : i1
            %shifted_d = arith.addi %padded_d, %shift_d : index
            %cd = arith.remui %shifted_d, %extent_d : index
            %padded_h = arith.addi %oh, %kh : index
            %low_h = arith.cmpi uge, %padded_h, %pad_h : index
            %high_h = arith.cmpi ule, %padded_h, %limit_h : index
            %inside_h = arith.andi %low_h, %high_h : i1
            %shifted_h = arith.addi %padded_h, %shift_h : index
            %ch = arith.remui %shifted_h, %extent_h : index
            %padded_w = arith.addi %ow, %kw : index
            %low_w = arith.cmpi uge, %padded_w, %pad_w : index
            %high_w = arith.cmpi ule, %padded_w, %limit_w : index
            %inside_w = arith.andi %low_w, %high_w : i1
            %shifted_w = arith.addi %padded_w, %shift_w : index
            %cw = arith.remui %shifted_w, %extent_w : index
            %inside_3 = arith.andi %inside_d, %inside_h : i1
            %inside = arith.andi %inside_3, %inside_w : i1
            %offset_d = arith.muli %cd, %stride_d : index
            %offset_h = arith.muli %ch, %stride_h : index
            %partial_0 = arith.addi %offset_d, %offset_h : index
            %column = arith.addi %partial_0, %cw : index
            %local = arith.addi %row, %column : index
            %address = arith.addi %base, %local : index
            %x = memref.load %input[%address] : memref<8xf32>
            %weight_row = arith.muli %ic, %weight_stride : index
            %tap_next = arith.addi %tap, %one : index
            %flip_product = arith.muli %tap_next, %last_tap : index
            %flipped = arith.remui %flip_product, %taps : index
            %weight_local = arith.addi %weight_row, %flipped : index
            %weight_index = arith.addi %weight_base, %weight_local : index
            %w = memref.load %weight[%weight_index] : memref<420xf32>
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
          }
          %out_index = arith.addi %out_base, %position : index
          memref.store %sum, %output[%out_index] : memref<480xf32>
        }
      }
      gpu.return
    }
  }
}
