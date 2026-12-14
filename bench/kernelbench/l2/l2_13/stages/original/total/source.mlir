module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @depth_total(%input: memref<134217728xf32>, %output: memref<4194304xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 16384 : index
      %count = arith.constant 32 : index
      %pitch = arith.constant 16384 : index
      %row_stride = arith.constant 524288 : index
      %initial = arith.constant 0.0 : f32
      scf.for %r = %zero to %rows step %one {
        %base = arith.muli %r, %row_stride : index
        %out_base = arith.muli %r, %columns : index
        scf.for %column = %zero to %columns step %one {
          %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
            %offset = arith.muli %k, %pitch : index
            %row_index = arith.addi %base, %offset : index
            %index = arith.addi %row_index, %column : index
            %x = memref.load %input[%index] : memref<134217728xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %folded, %output[%out_index] : memref<4194304xf32>
        }
      }
      gpu.return
    }
  }
}
