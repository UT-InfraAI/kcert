module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @mean_stage(%sums: memref<2xf32>, %output: memref<1xf32>, %active: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 2 : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant 64.0 : f32
      scf.for %slot = %zero to %active step %one {
        %base = arith.muli %slot, %rows : index
        scf.for %column = %zero to %one step %one {
          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
            %row_base = arith.addi %base, %row : index
            %index = arith.addi %row_base, %column : index
            %x = memref.load %sums[%index] : memref<2xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }
          %mean = arith.divf %total, %count : f32
          %out_index = arith.addi %slot, %column : index
          memref.store %mean, %output[%out_index] : memref<1xf32>
        }
      }
      gpu.return
    }
  }
}
