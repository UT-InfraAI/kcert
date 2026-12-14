module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @instance_moments(%x: memref<96xf32>, %s1: memref<6xf32>, %s2: memref<6xf32>, %planes: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 4 : index
      %columns = arith.constant 8 : index
      %packets = arith.constant 2 : index
      %lanes = arith.constant 4 : index
      %lane1 = arith.constant 1 : index
      %lane2 = arith.constant 2 : index
      %lane3 = arith.constant 3 : index
      %plane_pitch = arith.constant 32 : index
      %initial = arith.constant 0.0 : f32
      %negative_unit = arith.constant -1.0 : f32
      scf.for %plane = %zero to %planes step %one {
        %base = arith.muli %plane, %plane_pitch : index
        %out_base = arith.muli %plane, %packets : index
        scf.for %column = %zero to %packets step %one {
          %first = arith.muli %column, %lanes : index
          %shift = memref.load %x[%base] : memref<96xf32>
          %negated = arith.mulf %shift, %negative_unit : f32
          %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index0 = arith.addi %row_base, %first : index
            %index1 = arith.addi %index0, %lane1 : index
            %index2 = arith.addi %index0, %lane2 : index
            %index3 = arith.addi %index0, %lane3 : index
            %v0 = memref.load %x[%index0] : memref<96xf32>
            %d0 = arith.addf %v0, %negated : f32
            %a0 = arith.addf %a, %d0 : f32
            %q0 = arith.mulf %d0, %d0 : f32
            %b0 = arith.addf %b, %q0 : f32
            %v1 = memref.load %x[%index1] : memref<96xf32>
            %d1 = arith.addf %v1, %negated : f32
            %a1 = arith.addf %a0, %d1 : f32
            %q1 = arith.mulf %d1, %d1 : f32
            %b1 = arith.addf %b0, %q1 : f32
            %v2 = memref.load %x[%index2] : memref<96xf32>
            %d2 = arith.addf %v2, %negated : f32
            %a2 = arith.addf %a1, %d2 : f32
            %q2 = arith.mulf %d2, %d2 : f32
            %b2 = arith.addf %b1, %q2 : f32
            %v3 = memref.load %x[%index3] : memref<96xf32>
            %d3 = arith.addf %v3, %negated : f32
            %a_next = arith.addf %a2, %d3 : f32
            %q3 = arith.mulf %d3, %d3 : f32
            %b_next = arith.addf %b2, %q3 : f32
            scf.yield %a_next, %b_next : f32, f32
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %t1, %s1[%out_index] : memref<6xf32>
          memref.store %t2, %s2[%out_index] : memref<6xf32>
        }
      }
      gpu.return
    }
  }
}
