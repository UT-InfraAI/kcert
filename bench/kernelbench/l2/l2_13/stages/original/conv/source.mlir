module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @conv3d(%input: memref<12979200xf32>, %weight: memref<27648xf32>, %output: memref<16777216xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %out_channels = arith.constant 64 : index
      %plane = arith.constant 50700 : index
      %batch_stride = arith.constant 811200 : index
      %out_length = arith.constant 16384 : index
      %terms = arith.constant 432 : index
      %taps = arith.constant 27 : index
      %kernel_h = arith.constant 3 : index
      %kernel_w = arith.constant 3 : index
      %out_h = arith.constant 128 : index
      %out_w = arith.constant 128 : index
      %stride_d = arith.constant 16900 : index
      %stride_h = arith.constant 130 : index
      %zero_float = arith.constant 0.0 : f32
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
            %kw_rest = arith.divui %tap, %kernel_w : index
            %kh = arith.remui %kw_rest, %kernel_h : index
            %kd = arith.divui %kw_rest, %kernel_h : index
            %ow = arith.remui %position, %out_w : index
            %ow_rest = arith.divui %position, %out_w : index
            %oh = arith.remui %ow_rest, %out_h : index
            %od = arith.divui %ow_rest, %out_h : index
            %cd = arith.addi %od, %kd : index
            %ch = arith.addi %oh, %kh : index
            %cw = arith.addi %ow, %kw : index
            %offset_d = arith.muli %cd, %stride_d : index
            %offset_h = arith.muli %ch, %stride_h : index
            %partial_0 = arith.addi %offset_d, %offset_h : index
            %column = arith.addi %partial_0, %cw : index
            %local = arith.addi %row, %column : index
            %address = arith.addi %base, %local : index
            %x = memref.load %input[%address] : memref<12979200xf32>
            %weight_index = arith.addi %weight_base, %t : index
            %w = memref.load %weight[%weight_index] : memref<27648xf32>
            %next = math.fma %w, %x, %acc : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %position : index
          memref.store %sum, %output[%out_index] : memref<16777216xf32>
        }
      }
      gpu.return
    }
  }
}
