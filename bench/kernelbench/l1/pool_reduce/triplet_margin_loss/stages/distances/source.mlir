module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @triplet_distances(%anchor: memref<128xf32>, %positive: memref<128xf32>, %negative: memref<128xf32>, %partials: memref<16xf32>, %groups: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %owners = arith.constant 2 : index
      %group_owners = arith.constant 4 : index
      %steps = arith.constant 4 : index
      %lanes = arith.constant 4 : index
      %step_pitch = arith.constant 8 : index
      %row_pitch = arith.constant 32 : index
      %group_pitch = arith.constant 64 : index
      %out_pitch = arith.constant 8 : index
      %lane1 = arith.constant 1 : index
      %lane2 = arith.constant 2 : index
      %lane3 = arith.constant 3 : index
      %initial = arith.constant 0.0 : f32
      %negative_unit = arith.constant -1.0 : f32
      %eps = arith.constant 0x358637BD : f32
      scf.for %group = %zero to %groups step %one {
        %base = arith.muli %group, %group_pitch : index
        %out_base = arith.muli %group, %out_pitch : index
        scf.for %column = %zero to %group_owners step %one {
          %row = arith.divui %column, %owners : index
          %owner = arith.remui %column, %owners : index
          %row_offset = arith.muli %row, %row_pitch : index
          %first = arith.muli %owner, %lanes : index
          %row_base = arith.addi %base, %row_offset : index
          %owner_base = arith.addi %row_base, %first : index
          %pos, %neg = scf.for %step = %zero to %steps step %one iter_args(%acc_p = %initial, %acc_n = %initial) -> (f32, f32) {
            %offset = arith.muli %step, %step_pitch : index
            %index = arith.addi %owner_base, %offset : index
            %index1 = arith.addi %index, %lane1 : index
            %index2 = arith.addi %index, %lane2 : index
            %index3 = arith.addi %index, %lane3 : index
            %a0 = memref.load %anchor[%index] : memref<128xf32>
            %p0 = memref.load %positive[%index] : memref<128xf32>
            %n0 = memref.load %negative[%index] : memref<128xf32>
            %negated_p0 = arith.mulf %p0, %negative_unit : f32
            %difference_p0 = arith.addf %a0, %negated_p0 : f32
            %shifted_p0 = arith.addf %difference_p0, %eps : f32
            %square_p0 = arith.mulf %shifted_p0, %shifted_p0 : f32
            %sum_p0 = arith.addf %acc_p, %square_p0 : f32
            %negated_n0 = arith.mulf %n0, %negative_unit : f32
            %difference_n0 = arith.addf %a0, %negated_n0 : f32
            %shifted_n0 = arith.addf %difference_n0, %eps : f32
            %square_n0 = arith.mulf %shifted_n0, %shifted_n0 : f32
            %sum_n0 = arith.addf %acc_n, %square_n0 : f32
            %a1 = memref.load %anchor[%index1] : memref<128xf32>
            %p1 = memref.load %positive[%index1] : memref<128xf32>
            %n1 = memref.load %negative[%index1] : memref<128xf32>
            %negated_p1 = arith.mulf %p1, %negative_unit : f32
            %difference_p1 = arith.addf %a1, %negated_p1 : f32
            %shifted_p1 = arith.addf %difference_p1, %eps : f32
            %square_p1 = arith.mulf %shifted_p1, %shifted_p1 : f32
            %sum_p1 = arith.addf %sum_p0, %square_p1 : f32
            %negated_n1 = arith.mulf %n1, %negative_unit : f32
            %difference_n1 = arith.addf %a1, %negated_n1 : f32
            %shifted_n1 = arith.addf %difference_n1, %eps : f32
            %square_n1 = arith.mulf %shifted_n1, %shifted_n1 : f32
            %sum_n1 = arith.addf %sum_n0, %square_n1 : f32
            %a2 = memref.load %anchor[%index2] : memref<128xf32>
            %p2 = memref.load %positive[%index2] : memref<128xf32>
            %n2 = memref.load %negative[%index2] : memref<128xf32>
            %negated_p2 = arith.mulf %p2, %negative_unit : f32
            %difference_p2 = arith.addf %a2, %negated_p2 : f32
            %shifted_p2 = arith.addf %difference_p2, %eps : f32
            %square_p2 = arith.mulf %shifted_p2, %shifted_p2 : f32
            %sum_p2 = arith.addf %sum_p1, %square_p2 : f32
            %negated_n2 = arith.mulf %n2, %negative_unit : f32
            %difference_n2 = arith.addf %a2, %negated_n2 : f32
            %shifted_n2 = arith.addf %difference_n2, %eps : f32
            %square_n2 = arith.mulf %shifted_n2, %shifted_n2 : f32
            %sum_n2 = arith.addf %sum_n1, %square_n2 : f32
            %a3 = memref.load %anchor[%index3] : memref<128xf32>
            %p3 = memref.load %positive[%index3] : memref<128xf32>
            %n3 = memref.load %negative[%index3] : memref<128xf32>
            %negated_p3 = arith.mulf %p3, %negative_unit : f32
            %difference_p3 = arith.addf %a3, %negated_p3 : f32
            %shifted_p3 = arith.addf %difference_p3, %eps : f32
            %square_p3 = arith.mulf %shifted_p3, %shifted_p3 : f32
            %next_p = arith.addf %sum_p2, %square_p3 : f32
            %negated_n3 = arith.mulf %n3, %negative_unit : f32
            %difference_n3 = arith.addf %a3, %negated_n3 : f32
            %shifted_n3 = arith.addf %difference_n3, %eps : f32
            %square_n3 = arith.mulf %shifted_n3, %shifted_n3 : f32
            %next_n = arith.addf %sum_n2, %square_n3 : f32
            scf.yield %next_p, %next_n : f32, f32
          }
          %pos_index = arith.addi %out_base, %column : index
          memref.store %pos, %partials[%pos_index] : memref<16xf32>
          %neg_base = arith.addi %out_base, %group_owners : index
          %neg_index = arith.addi %neg_base, %column : index
          memref.store %neg, %partials[%neg_index] : memref<16xf32>
        }
      }
      gpu.return
    }
  }
}
