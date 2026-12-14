module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @softmax(%input: memref<12xf32>, %output: memref<12xf32>, %rows: index) kernel {
      %zero_index = arith.constant 0 : index
      %step = arith.constant 1 : index
      %width = arith.constant 4 : index
      %zero = arith.constant 0.0 : f32
      %minus_one = arith.constant -1.0 : f32
      %negative_infinity = arith.constant 0xFF800000 : f32
      scf.for %row = %zero_index to %rows step %step {
        %base = arith.muli %row, %width : index
        %maximum = scf.for %col = %zero_index to %width step %step iter_args(%running_max = %negative_infinity) -> f32 {
          %index = arith.addi %base, %col : index
          %x = memref.load %input[%index] : memref<12xf32>
          %greater = arith.cmpf ogt, %x, %running_max : f32
          %unordered = arith.cmpf uno, %x, %x : f32
          %ordered_max = arith.select %greater, %x, %running_max : f32
          %next_max = arith.select %unordered, %x, %ordered_max : f32
          scf.yield %next_max : f32
        }
        %negative_max = arith.mulf %maximum, %minus_one : f32
        %sum = scf.for %col = %zero_index to %width step %step iter_args(%running_sum = %zero) -> f32 {
          %index = arith.addi %base, %col : index
          %x = memref.load %input[%index] : memref<12xf32>
          %shifted = arith.addf %x, %negative_max : f32
          %exponential = math.exp %shifted : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        }
        scf.for %col = %zero_index to %width step %step {
          %index = arith.addi %base, %col : index
          %x = memref.load %input[%index] : memref<12xf32>
          %shifted = arith.addf %x, %negative_max : f32
          %exponential = math.exp %shifted : f32
          %normalized = arith.divf %exponential, %sum : f32
          memref.store %normalized, %output[%index] : memref<12xf32>
        }
      }
      gpu.return
    }
  }
}
