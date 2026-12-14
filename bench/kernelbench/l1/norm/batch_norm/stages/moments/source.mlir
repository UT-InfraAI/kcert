module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @batch_moments(%x: memref<192xf32>, %s1: memref<24xf32>, %s2: memref<24xf32>, %channels: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 2 : index
      %columns = arith.constant 16 : index
      %packets = arith.constant 4 : index
      %owners = arith.constant 8 : index
      %channel_count = arith.constant 3 : index
      %lanes = arith.constant 4 : index
      %lane1 = arith.constant 1 : index
      %lane2 = arith.constant 2 : index
      %lane3 = arith.constant 3 : index
      %plane_pitch = arith.constant 32 : index
      %initial = arith.constant 0.0 : f32
      scf.for %channel = %zero to %channels step %one {
        %out_base = arith.muli %channel, %owners : index
        %shift_index = arith.muli %channel, %plane_pitch : index
        scf.for %packet = %zero to %owners step %one {
          %sample = arith.divui %packet, %packets : index
          %column = arith.remui %packet, %packets : index
          %scaled = arith.muli %sample, %channel_count : index
          %plane = arith.addi %scaled, %channel : index
          %base = arith.muli %plane, %plane_pitch : index
          %first = arith.muli %column, %lanes : index
          %shift = memref.load %x[%shift_index] : memref<192xf32>
          %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index0 = arith.addi %row_base, %first : index
            %index1 = arith.addi %index0, %lane1 : index
            %index2 = arith.addi %index0, %lane2 : index
            %index3 = arith.addi %index0, %lane3 : index
            %v0 = memref.load %x[%index0] : memref<192xf32>
            %d0 = arith.subf %v0, %shift : f32
            %q0 = arith.mulf %d0, %d0 : f32
            %v1 = memref.load %x[%index1] : memref<192xf32>
            %d1 = arith.subf %v1, %shift : f32
            %q1 = arith.mulf %d1, %d1 : f32
            %v2 = memref.load %x[%index2] : memref<192xf32>
            %d2 = arith.subf %v2, %shift : f32
            %q2 = arith.mulf %d2, %d2 : f32
            %v3 = memref.load %x[%index3] : memref<192xf32>
            %d3 = arith.subf %v3, %shift : f32
            %q3 = arith.mulf %d3, %d3 : f32
            %r0_0 = arith.addf %d0, %d1 : f32
            %r0_1 = arith.addf %d2, %d3 : f32
            %r1_0 = arith.addf %r0_0, %r0_1 : f32
            %w0_0 = arith.addf %q0, %q1 : f32
            %w0_1 = arith.addf %q2, %q3 : f32
            %w1_0 = arith.addf %w0_0, %w0_1 : f32
            %a_next = arith.addf %a, %r1_0 : f32
            %b_next = arith.addf %b, %w1_0 : f32
            scf.yield %a_next, %b_next : f32, f32
          }
          %out_index = arith.addi %out_base, %packet : index
          memref.store %t1, %s1[%out_index] : memref<24xf32>
          memref.store %t2, %s2[%out_index] : memref<24xf32>
        }
      }
      gpu.return
    }
  }
}
