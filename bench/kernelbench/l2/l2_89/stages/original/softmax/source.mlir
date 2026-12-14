module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @channel_softmax_swish_max(%input: memref<33554432xf32>, %subtract: memref<16xf32>, %output: memref<2097152xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant 16 : index
      %columns = arith.constant 16384 : index
      %row_stride = arith.constant 262144 : index
      %zero_float = arith.constant 0.0 : f32
      %negative_infinity = arith.constant 0xFF800000 : f32
      %c_zero = arith.constant 0.0 : f32
      %c_one = arith.constant 1.0 : f32
      %c_minus_one = arith.constant -1.0 : f32
      scf.for %r = %zero to %rows step %one {
        %base = arith.muli %r, %row_stride : index
        scf.for %column = %zero to %columns step %one {
          %column_base = arith.addi %base, %column : index
          %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
            %subtract_value = memref.load %subtract[%k] : memref<16xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<33554432xf32>
            %greater = arith.cmpf ogt, %x, %running_max : f32
            %unordered = arith.cmpf uno, %x, %x : f32
            %ordered_max = arith.select %greater, %x, %running_max : f32
            %next_max = arith.select %unordered, %x, %ordered_max : f32
            scf.yield %next_max : f32
          }
          %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
            %subtract_value = memref.load %subtract[%k] : memref<16xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<33554432xf32>
            %shifted = arith.subf %x, %maximum : f32
            %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %next_sum = arith.addf %running_sum, %exponential : f32
            scf.yield %next_sum : f32
          }
          %reduced = scf.for %k = %zero to %width step %one iter_args(%running_out = %negative_infinity) -> (f32) {
            %subtract_value = memref.load %subtract[%k] : memref<16xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<33554432xf32>
            %shifted = arith.subf %x, %maximum : f32
            %e = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %y = arith.divf %e, %sum : f32
            %post0 = arith.subf %y, %subtract_value : f32
            %post1_s0_negative = arith.cmpf ogt, %c_zero, %post0 : f32
            %post1_s0_negated = arith.mulf %post0, %c_minus_one : f32
            %post1_s0_argument = arith.select %post1_s0_negative, %post0, %post1_s0_negated : f32
            %post1_s0_exp = math.exp %post1_s0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %post1_s0_denominator = arith.addf %c_one, %post1_s0_exp : f32
            %post1_s0_numerator = arith.select %post1_s0_negative, %post1_s0_exp, %c_one : f32
            %post1_s0 = arith.divf %post1_s0_numerator, %post1_s0_denominator : f32
            %post1 = arith.mulf %post1_s0, %post0 : f32
            %greater_out = arith.cmpf ogt, %post1, %running_out : f32
            %unordered_out = arith.cmpf uno, %post1, %post1 : f32
            %ordered_out = arith.select %greater_out, %post1, %running_out : f32
            %next_out = arith.select %unordered_out, %post1, %ordered_out : f32
            scf.yield %next_out : f32
          }
          %out_base = arith.muli %r, %columns : index
          %out_index = arith.addi %out_base, %column : index
          memref.store %reduced, %output[%out_index] : memref<2097152xf32>
        }
      }
      gpu.return
    }
  }
}
