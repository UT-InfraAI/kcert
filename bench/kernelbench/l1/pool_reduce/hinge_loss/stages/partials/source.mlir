module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @hinge_partials(%predictions: memref<64xf32>, %targets: memref<8xf32>, %partials: memref<4xf32>, %groups: index) kernel {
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
      %unit = arith.constant 1.0 : f32
      %negative_unit = arith.constant -1.0 : f32
      scf.for %group = %zero to %groups step %one {
        %base = arith.muli %group, %group_pitch : index
        %out_base = arith.muli %group, %packets : index
        scf.for %column = %zero to %packets step %one {
          %first = arith.muli %column, %lanes : index
          %column1 = arith.addi %first, %lane1 : index
          %column2 = arith.addi %first, %lane2 : index
          %column3 = arith.addi %first, %lane3 : index
          %target0 = memref.load %targets[%first] : memref<8xf32>
          %negated0 = arith.mulf %target0, %negative_unit : f32
          %target1 = memref.load %targets[%column1] : memref<8xf32>
          %negated1 = arith.mulf %target1, %negative_unit : f32
          %target2 = memref.load %targets[%column2] : memref<8xf32>
          %negated2 = arith.mulf %target2, %negative_unit : f32
          %target3 = memref.load %targets[%column3] : memref<8xf32>
          %negated3 = arith.mulf %target3, %negative_unit : f32
          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %first : index
            %index1 = arith.addi %index, %lane1 : index
            %index2 = arith.addi %index, %lane2 : index
            %index3 = arith.addi %index, %lane3 : index
            %x0 = memref.load %predictions[%index] : memref<64xf32>
            %product0 = arith.mulf %x0, %negated0 : f32
            %margin0 = arith.addf %unit, %product0 : f32
            %nonpositive0 = arith.cmpf ole, %margin0, %initial : f32
            %hinge0 = arith.select %nonpositive0, %initial, %margin0 : f32
            %partial0 = arith.addf %acc, %hinge0 : f32
            %x1 = memref.load %predictions[%index1] : memref<64xf32>
            %product1 = arith.mulf %x1, %negated1 : f32
            %margin1 = arith.addf %unit, %product1 : f32
            %nonpositive1 = arith.cmpf ole, %margin1, %initial : f32
            %hinge1 = arith.select %nonpositive1, %initial, %margin1 : f32
            %partial1 = arith.addf %partial0, %hinge1 : f32
            %x2 = memref.load %predictions[%index2] : memref<64xf32>
            %product2 = arith.mulf %x2, %negated2 : f32
            %margin2 = arith.addf %unit, %product2 : f32
            %nonpositive2 = arith.cmpf ole, %margin2, %initial : f32
            %hinge2 = arith.select %nonpositive2, %initial, %margin2 : f32
            %partial2 = arith.addf %partial1, %hinge2 : f32
            %x3 = memref.load %predictions[%index3] : memref<64xf32>
            %product3 = arith.mulf %x3, %negated3 : f32
            %margin3 = arith.addf %unit, %product3 : f32
            %nonpositive3 = arith.cmpf ole, %margin3, %initial : f32
            %hinge3 = arith.select %nonpositive3, %initial, %margin3 : f32
            %next = arith.addf %partial2, %hinge3 : f32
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
