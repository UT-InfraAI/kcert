module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @depthwise_conv2d(%input: memref<1120xf32>, %weight: memref<72xf32>, %output: memref<1120xf32>, %planes: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %channels = arith.constant 8 : index
      %height = arith.constant 5 : index
      %width = arith.constant 14 : index
      %height_less_one = arith.constant 4 : index
      %width_less_one = arith.constant 13 : index
      %plane = arith.constant 70 : index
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
            %x = memref.load %input[%address] : memref<1120xf32>
            %weight_index = arith.addi %weight_base, %tap : index
            %w = memref.load %weight[%weight_index] : memref<72xf32>
            %product = math.fma %w, %x, %acc : f32
            %next = arith.select %inside, %product, %acc : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %base, %position : index
          memref.store %sum, %output[%out_index] : memref<1120xf32>
        }
      }
      gpu.return
    }
  }
}
