module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @l1_mean(%partial: memref<15xf32>, %mean: memref<3xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 5 : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant 20.0 : f32
      scf.for %row = %zero to %rows step %one {
        %base = arith.muli %row, %columns : index
        scf.for %slot = %zero to %one step %one {
          %total = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
            %row_index = arith.addi %base, %column : index
            %index = arith.addi %row_index, %slot : index
            %x = memref.load %partial[%index] : memref<15xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }
          %average = arith.divf %total, %count : f32
          %out_index = arith.addi %row, %slot : index
          memref.store %average, %mean[%out_index] : memref<3xf32>
        }
      }
      gpu.return
    }
  }
}
