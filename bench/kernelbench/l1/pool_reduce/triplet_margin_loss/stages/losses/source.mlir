module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @triplet_losses(%partials: memref<16xf32>, %losses: memref<4xf32>, %groups: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %owners = arith.constant 2 : index
      %group_rows = arith.constant 2 : index
      %row_lanes = arith.constant 2 : index
      %lane_pitch = arith.constant 8 : index
      %negative_pitch = arith.constant 4 : index
      %initial = arith.constant 0.0 : f32
      %negative_unit = arith.constant -1.0 : f32
      %margin = arith.constant 1.0 : f32
      scf.for %group = %zero to %groups step %one {
        %out_base = arith.muli %group, %group_rows : index
        scf.for %column = %zero to %group_rows step %one {
          %row = arith.addi %out_base, %column : index
          %lane_group = arith.divui %row, %row_lanes : index
          %lane_row = arith.remui %row, %row_lanes : index
          %group_offset = arith.muli %lane_group, %lane_pitch : index
          %row_offset = arith.muli %lane_row, %owners : index
          %row_base = arith.addi %group_offset, %row_offset : index
          %neg_base = arith.addi %row_base, %negative_pitch : index
          %pos, %neg = scf.for %owner = %zero to %owners step %one iter_args(%acc_p = %initial, %acc_n = %initial) -> (f32, f32) {
            %pos_index = arith.addi %row_base, %owner : index
            %neg_index = arith.addi %neg_base, %owner : index
            %x = memref.load %partials[%pos_index] : memref<16xf32>
            %y = memref.load %partials[%neg_index] : memref<16xf32>
            %next_p = arith.addf %acc_p, %x : f32
            %next_n = arith.addf %acc_n, %y : f32
            scf.yield %next_p, %next_n : f32, f32
          }
          %distance_p = math.sqrt %pos : f32
          %distance_n = math.sqrt %neg : f32
          %shifted = arith.addf %margin, %distance_p : f32
          %negated = arith.mulf %distance_n, %negative_unit : f32
          %gap = arith.addf %shifted, %negated : f32
          %below = arith.cmpf ogt, %initial, %gap : f32
          %loss = arith.select %below, %initial, %gap : f32
          %out_index = arith.addi %out_base, %column : index
          memref.store %loss, %losses[%out_index] : memref<4xf32>
        }
      }
      gpu.return
    }
  }
}
