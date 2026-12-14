module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @mse_partials(%predictions: memref<64xf32>, %targets: memref<64xf32>, %partials: memref<4xf32>, %groups: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 4 : index
      %columns = arith.constant 8 : index
      %packets = arith.constant 2 : index
      %lanes = arith.constant 4 : index
      %lane1 = arith.constant 1 : index
      %lane2 = arith.constant 2 : index
      %lane3 = arith.constant 3 : index
      %group_pitch = arith.constant 32 : index
      %initial = arith.constant 0.0 : f32
      scf.for %group = %zero to %groups step %one {
        %base = arith.muli %group, %group_pitch : index
        %out_base = arith.muli %group, %packets : index
        scf.for %column = %zero to %packets step %one {
          %first = arith.muli %column, %lanes : index
          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %first : index
            %index1 = arith.addi %index, %lane1 : index
            %index2 = arith.addi %index, %lane2 : index
            %index3 = arith.addi %index, %lane3 : index
            %x0 = memref.load %predictions[%index] : memref<64xf32>
            %y0 = memref.load %targets[%index] : memref<64xf32>
            %difference0 = arith.subf %x0, %y0 : f32
            %square0 = arith.mulf %difference0, %difference0 : f32
            %partial0 = arith.addf %acc, %square0 : f32
            %x1 = memref.load %predictions[%index1] : memref<64xf32>
            %y1 = memref.load %targets[%index1] : memref<64xf32>
            %difference1 = arith.subf %x1, %y1 : f32
            %square1 = arith.mulf %difference1, %difference1 : f32
            %partial1 = arith.addf %partial0, %square1 : f32
            %x2 = memref.load %predictions[%index2] : memref<64xf32>
            %y2 = memref.load %targets[%index2] : memref<64xf32>
            %difference2 = arith.subf %x2, %y2 : f32
            %square2 = arith.mulf %difference2, %difference2 : f32
            %partial2 = arith.addf %partial1, %square2 : f32
            %x3 = memref.load %predictions[%index3] : memref<64xf32>
            %y3 = memref.load %targets[%index3] : memref<64xf32>
            %difference3 = arith.subf %x3, %y3 : f32
            %square3 = arith.mulf %difference3, %difference3 : f32
            %next = arith.addf %partial2, %square3 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %total, %partials[%out_index] : memref<4xf32>
        }
      }
      gpu.return
    }
  }
}
