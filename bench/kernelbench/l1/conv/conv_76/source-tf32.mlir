module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @conv1d(%input: memref<56xf32>, %weight: memref<12xf32>, %output: memref<8xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %out_channels = arith.constant 2 : index
      %length = arith.constant 14 : index
      %batch_stride = arith.constant 28 : index
      %out_length = arith.constant 2 : index
      %terms = arith.constant 6 : index
      %kernel_width = arith.constant 3 : index
      %step_w = arith.constant 3 : index
      %dilation_w = arith.constant 4 : index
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
            %scaled_w = arith.muli %position, %step_w : index
            %spread_w = arith.muli %tap, %dilation_w : index
            %column = arith.addi %scaled_w, %spread_w : index
            %local = arith.addi %row, %column : index
            %address = arith.addi %base, %local : index
            %x = memref.load %input[%address] : memref<56xf32>
            %weight_index = arith.addi %weight_base, %t : index
            %w = memref.load %weight[%weight_index] : memref<12xf32>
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
          }
          %out_index = arith.addi %out_base, %position : index
          memref.store %sum, %output[%out_index] : memref<8xf32>
        }
      }
      gpu.return
    }
  }
}
