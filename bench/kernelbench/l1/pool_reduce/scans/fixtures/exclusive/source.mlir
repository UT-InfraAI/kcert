module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @cumsum_exclusive(%input: memref<15xf32>, %output: memref<15xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 5 : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %rows step %one {
        %base = arith.muli %row, %columns : index
        %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : memref<15xf32>
          memref.store %acc, %output[%index] : memref<15xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        }
      }
      gpu.return
    }
  }
}
