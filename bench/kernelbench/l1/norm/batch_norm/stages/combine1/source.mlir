module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @batch_combine1(%s1: memref<24xf32>, %s2: memref<24xf32>, %t1: memref<12xf32>, %t2: memref<12xf32>, %channels: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 2 : index
      %columns = arith.constant 4 : index
      %channel_pitch = arith.constant 8 : index
      %initial = arith.constant 0.0 : f32
      scf.for %channel = %zero to %channels step %one {
        %base = arith.muli %channel, %channel_pitch : index
        %out_base = arith.muli %channel, %columns : index
        scf.for %column = %zero to %columns step %one {
          %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %column : index
            %p1 = memref.load %s1[%index] : memref<24xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %s2[%index] : memref<24xf32>
            %b_next = arith.addf %b, %p2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %u1, %t1[%out_index] : memref<12xf32>
          memref.store %u2, %t2[%out_index] : memref<12xf32>
        }
      }
      gpu.return
    }
  }
}
