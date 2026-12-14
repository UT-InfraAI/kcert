module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @channel_softmax_tanh(%input: memref<1024xf32>, %conv_bias: memref<8xf32>, %bias: memref<8xf32>, %output: memref<1024xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant 8 : index
      %columns = arith.constant 64 : index
      %row_stride = arith.constant 512 : index
      %channel_0 = arith.constant 0 : index
      %channel_1 = arith.constant 1 : index
      %channel_2 = arith.constant 2 : index
      %channel_3 = arith.constant 3 : index
      %channel_4 = arith.constant 4 : index
      %channel_5 = arith.constant 5 : index
      %channel_6 = arith.constant 6 : index
      %channel_7 = arith.constant 7 : index
      %zero_float = arith.constant 0.0 : f32
      %negative_infinity = arith.constant 0xFF800000 : f32
      %c_n32 = arith.constant 4.0 : f32
      %c_zero = arith.constant 0.0 : f32
      %c_one = arith.constant 1.0 : f32
      %c_two = arith.constant 2.0 : f32
      %c_minus_two = arith.constant -2.0 : f32
      %c_minus_one = arith.constant -1.0 : f32
      scf.for %r = %zero to %rows step %one {
        %base = arith.muli %r, %row_stride : index
        scf.for %column = %zero to %columns step %one {
          %column_base = arith.addi %base, %column : index
          %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
            %conv_bias_value = memref.load %conv_bias[%k] : memref<8xf32>
            %bias_value = memref.load %bias[%k] : memref<8xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<1024xf32>
            %pre0 = arith.divf %x, %c_n32 : f32
            %pre1 = arith.addf %pre0, %conv_bias_value : f32
            %pre2 = arith.addf %pre1, %bias_value : f32
            %greater = arith.cmpf ogt, %pre2, %running_max : f32
            %unordered = arith.cmpf uno, %pre2, %pre2 : f32
            %ordered_max = arith.select %greater, %pre2, %running_max : f32
            %next_max = arith.select %unordered, %pre2, %ordered_max : f32
            scf.yield %next_max : f32
          }
          %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
            %conv_bias_value = memref.load %conv_bias[%k] : memref<8xf32>
            %bias_value = memref.load %bias[%k] : memref<8xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<1024xf32>
            %pre0 = arith.divf %x, %c_n32 : f32
            %pre1 = arith.addf %pre0, %conv_bias_value : f32
            %pre2 = arith.addf %pre1, %bias_value : f32
            %shifted = arith.subf %pre2, %maximum : f32
            %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %next_sum = arith.addf %running_sum, %exponential : f32
            scf.yield %next_sum : f32
          }
          %s0_conv_bias_value = memref.load %conv_bias[%channel_0] : memref<8xf32>
          %s0_bias_value = memref.load %bias[%channel_0] : memref<8xf32>
          %s0_offset = arith.muli %channel_0, %columns : index
          %s0_index = arith.addi %column_base, %s0_offset : index
          %s0_x = memref.load %input[%s0_index] : memref<1024xf32>
          %s0_pre0 = arith.divf %s0_x, %c_n32 : f32
          %s0_pre1 = arith.addf %s0_pre0, %s0_conv_bias_value : f32
          %s0_pre2 = arith.addf %s0_pre1, %s0_bias_value : f32
          %s0_shifted = arith.subf %s0_pre2, %maximum : f32
          %s0_e = math.exp %s0_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s0_y = arith.divf %s0_e, %sum : f32
          %s0_post0_negative = arith.cmpf ogt, %c_zero, %s0_y : f32
          %s0_post0_doubled = arith.mulf %s0_y, %c_two : f32
          %s0_post0_negated = arith.mulf %s0_y, %c_minus_two : f32
          %s0_post0_argument = arith.select %s0_post0_negative, %s0_post0_doubled, %s0_post0_negated : f32
          %s0_post0_exp = math.exp %s0_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s0_post0_numerator = arith.subf %c_one, %s0_post0_exp : f32
          %s0_post0_denominator = arith.addf %c_one, %s0_post0_exp : f32
          %s0_post0_quotient = arith.divf %s0_post0_numerator, %s0_post0_denominator : f32
          %s0_post0_flipped = arith.mulf %s0_post0_quotient, %c_minus_one : f32
          %s0_post0 = arith.select %s0_post0_negative, %s0_post0_flipped, %s0_post0_quotient : f32
          %s0_post1 = arith.mulf %s0_post0, %c_two : f32
          memref.store %s0_post1, %output[%s0_index] : memref<1024xf32>
          %s1_conv_bias_value = memref.load %conv_bias[%channel_1] : memref<8xf32>
          %s1_bias_value = memref.load %bias[%channel_1] : memref<8xf32>
          %s1_offset = arith.muli %channel_1, %columns : index
          %s1_index = arith.addi %column_base, %s1_offset : index
          %s1_x = memref.load %input[%s1_index] : memref<1024xf32>
          %s1_pre0 = arith.divf %s1_x, %c_n32 : f32
          %s1_pre1 = arith.addf %s1_pre0, %s1_conv_bias_value : f32
          %s1_pre2 = arith.addf %s1_pre1, %s1_bias_value : f32
          %s1_shifted = arith.subf %s1_pre2, %maximum : f32
          %s1_e = math.exp %s1_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s1_y = arith.divf %s1_e, %sum : f32
          %s1_post0_negative = arith.cmpf ogt, %c_zero, %s1_y : f32
          %s1_post0_doubled = arith.mulf %s1_y, %c_two : f32
          %s1_post0_negated = arith.mulf %s1_y, %c_minus_two : f32
          %s1_post0_argument = arith.select %s1_post0_negative, %s1_post0_doubled, %s1_post0_negated : f32
          %s1_post0_exp = math.exp %s1_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s1_post0_numerator = arith.subf %c_one, %s1_post0_exp : f32
          %s1_post0_denominator = arith.addf %c_one, %s1_post0_exp : f32
          %s1_post0_quotient = arith.divf %s1_post0_numerator, %s1_post0_denominator : f32
          %s1_post0_flipped = arith.mulf %s1_post0_quotient, %c_minus_one : f32
          %s1_post0 = arith.select %s1_post0_negative, %s1_post0_flipped, %s1_post0_quotient : f32
          %s1_post1 = arith.mulf %s1_post0, %c_two : f32
          memref.store %s1_post1, %output[%s1_index] : memref<1024xf32>
          %s2_conv_bias_value = memref.load %conv_bias[%channel_2] : memref<8xf32>
          %s2_bias_value = memref.load %bias[%channel_2] : memref<8xf32>
          %s2_offset = arith.muli %channel_2, %columns : index
          %s2_index = arith.addi %column_base, %s2_offset : index
          %s2_x = memref.load %input[%s2_index] : memref<1024xf32>
          %s2_pre0 = arith.divf %s2_x, %c_n32 : f32
          %s2_pre1 = arith.addf %s2_pre0, %s2_conv_bias_value : f32
          %s2_pre2 = arith.addf %s2_pre1, %s2_bias_value : f32
          %s2_shifted = arith.subf %s2_pre2, %maximum : f32
          %s2_e = math.exp %s2_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s2_y = arith.divf %s2_e, %sum : f32
          %s2_post0_negative = arith.cmpf ogt, %c_zero, %s2_y : f32
          %s2_post0_doubled = arith.mulf %s2_y, %c_two : f32
          %s2_post0_negated = arith.mulf %s2_y, %c_minus_two : f32
          %s2_post0_argument = arith.select %s2_post0_negative, %s2_post0_doubled, %s2_post0_negated : f32
          %s2_post0_exp = math.exp %s2_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s2_post0_numerator = arith.subf %c_one, %s2_post0_exp : f32
          %s2_post0_denominator = arith.addf %c_one, %s2_post0_exp : f32
          %s2_post0_quotient = arith.divf %s2_post0_numerator, %s2_post0_denominator : f32
          %s2_post0_flipped = arith.mulf %s2_post0_quotient, %c_minus_one : f32
          %s2_post0 = arith.select %s2_post0_negative, %s2_post0_flipped, %s2_post0_quotient : f32
          %s2_post1 = arith.mulf %s2_post0, %c_two : f32
          memref.store %s2_post1, %output[%s2_index] : memref<1024xf32>
          %s3_conv_bias_value = memref.load %conv_bias[%channel_3] : memref<8xf32>
          %s3_bias_value = memref.load %bias[%channel_3] : memref<8xf32>
          %s3_offset = arith.muli %channel_3, %columns : index
          %s3_index = arith.addi %column_base, %s3_offset : index
          %s3_x = memref.load %input[%s3_index] : memref<1024xf32>
          %s3_pre0 = arith.divf %s3_x, %c_n32 : f32
          %s3_pre1 = arith.addf %s3_pre0, %s3_conv_bias_value : f32
          %s3_pre2 = arith.addf %s3_pre1, %s3_bias_value : f32
          %s3_shifted = arith.subf %s3_pre2, %maximum : f32
          %s3_e = math.exp %s3_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s3_y = arith.divf %s3_e, %sum : f32
          %s3_post0_negative = arith.cmpf ogt, %c_zero, %s3_y : f32
          %s3_post0_doubled = arith.mulf %s3_y, %c_two : f32
          %s3_post0_negated = arith.mulf %s3_y, %c_minus_two : f32
          %s3_post0_argument = arith.select %s3_post0_negative, %s3_post0_doubled, %s3_post0_negated : f32
          %s3_post0_exp = math.exp %s3_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s3_post0_numerator = arith.subf %c_one, %s3_post0_exp : f32
          %s3_post0_denominator = arith.addf %c_one, %s3_post0_exp : f32
          %s3_post0_quotient = arith.divf %s3_post0_numerator, %s3_post0_denominator : f32
          %s3_post0_flipped = arith.mulf %s3_post0_quotient, %c_minus_one : f32
          %s3_post0 = arith.select %s3_post0_negative, %s3_post0_flipped, %s3_post0_quotient : f32
          %s3_post1 = arith.mulf %s3_post0, %c_two : f32
          memref.store %s3_post1, %output[%s3_index] : memref<1024xf32>
          %s4_conv_bias_value = memref.load %conv_bias[%channel_4] : memref<8xf32>
          %s4_bias_value = memref.load %bias[%channel_4] : memref<8xf32>
          %s4_offset = arith.muli %channel_4, %columns : index
          %s4_index = arith.addi %column_base, %s4_offset : index
          %s4_x = memref.load %input[%s4_index] : memref<1024xf32>
          %s4_pre0 = arith.divf %s4_x, %c_n32 : f32
          %s4_pre1 = arith.addf %s4_pre0, %s4_conv_bias_value : f32
          %s4_pre2 = arith.addf %s4_pre1, %s4_bias_value : f32
          %s4_shifted = arith.subf %s4_pre2, %maximum : f32
          %s4_e = math.exp %s4_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s4_y = arith.divf %s4_e, %sum : f32
          %s4_post0_negative = arith.cmpf ogt, %c_zero, %s4_y : f32
          %s4_post0_doubled = arith.mulf %s4_y, %c_two : f32
          %s4_post0_negated = arith.mulf %s4_y, %c_minus_two : f32
          %s4_post0_argument = arith.select %s4_post0_negative, %s4_post0_doubled, %s4_post0_negated : f32
          %s4_post0_exp = math.exp %s4_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s4_post0_numerator = arith.subf %c_one, %s4_post0_exp : f32
          %s4_post0_denominator = arith.addf %c_one, %s4_post0_exp : f32
          %s4_post0_quotient = arith.divf %s4_post0_numerator, %s4_post0_denominator : f32
          %s4_post0_flipped = arith.mulf %s4_post0_quotient, %c_minus_one : f32
          %s4_post0 = arith.select %s4_post0_negative, %s4_post0_flipped, %s4_post0_quotient : f32
          %s4_post1 = arith.mulf %s4_post0, %c_two : f32
          memref.store %s4_post1, %output[%s4_index] : memref<1024xf32>
          %s5_conv_bias_value = memref.load %conv_bias[%channel_5] : memref<8xf32>
          %s5_bias_value = memref.load %bias[%channel_5] : memref<8xf32>
          %s5_offset = arith.muli %channel_5, %columns : index
          %s5_index = arith.addi %column_base, %s5_offset : index
          %s5_x = memref.load %input[%s5_index] : memref<1024xf32>
          %s5_pre0 = arith.divf %s5_x, %c_n32 : f32
          %s5_pre1 = arith.addf %s5_pre0, %s5_conv_bias_value : f32
          %s5_pre2 = arith.addf %s5_pre1, %s5_bias_value : f32
          %s5_shifted = arith.subf %s5_pre2, %maximum : f32
          %s5_e = math.exp %s5_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s5_y = arith.divf %s5_e, %sum : f32
          %s5_post0_negative = arith.cmpf ogt, %c_zero, %s5_y : f32
          %s5_post0_doubled = arith.mulf %s5_y, %c_two : f32
          %s5_post0_negated = arith.mulf %s5_y, %c_minus_two : f32
          %s5_post0_argument = arith.select %s5_post0_negative, %s5_post0_doubled, %s5_post0_negated : f32
          %s5_post0_exp = math.exp %s5_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s5_post0_numerator = arith.subf %c_one, %s5_post0_exp : f32
          %s5_post0_denominator = arith.addf %c_one, %s5_post0_exp : f32
          %s5_post0_quotient = arith.divf %s5_post0_numerator, %s5_post0_denominator : f32
          %s5_post0_flipped = arith.mulf %s5_post0_quotient, %c_minus_one : f32
          %s5_post0 = arith.select %s5_post0_negative, %s5_post0_flipped, %s5_post0_quotient : f32
          %s5_post1 = arith.mulf %s5_post0, %c_two : f32
          memref.store %s5_post1, %output[%s5_index] : memref<1024xf32>
          %s6_conv_bias_value = memref.load %conv_bias[%channel_6] : memref<8xf32>
          %s6_bias_value = memref.load %bias[%channel_6] : memref<8xf32>
          %s6_offset = arith.muli %channel_6, %columns : index
          %s6_index = arith.addi %column_base, %s6_offset : index
          %s6_x = memref.load %input[%s6_index] : memref<1024xf32>
          %s6_pre0 = arith.divf %s6_x, %c_n32 : f32
          %s6_pre1 = arith.addf %s6_pre0, %s6_conv_bias_value : f32
          %s6_pre2 = arith.addf %s6_pre1, %s6_bias_value : f32
          %s6_shifted = arith.subf %s6_pre2, %maximum : f32
          %s6_e = math.exp %s6_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s6_y = arith.divf %s6_e, %sum : f32
          %s6_post0_negative = arith.cmpf ogt, %c_zero, %s6_y : f32
          %s6_post0_doubled = arith.mulf %s6_y, %c_two : f32
          %s6_post0_negated = arith.mulf %s6_y, %c_minus_two : f32
          %s6_post0_argument = arith.select %s6_post0_negative, %s6_post0_doubled, %s6_post0_negated : f32
          %s6_post0_exp = math.exp %s6_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s6_post0_numerator = arith.subf %c_one, %s6_post0_exp : f32
          %s6_post0_denominator = arith.addf %c_one, %s6_post0_exp : f32
          %s6_post0_quotient = arith.divf %s6_post0_numerator, %s6_post0_denominator : f32
          %s6_post0_flipped = arith.mulf %s6_post0_quotient, %c_minus_one : f32
          %s6_post0 = arith.select %s6_post0_negative, %s6_post0_flipped, %s6_post0_quotient : f32
          %s6_post1 = arith.mulf %s6_post0, %c_two : f32
          memref.store %s6_post1, %output[%s6_index] : memref<1024xf32>
          %s7_conv_bias_value = memref.load %conv_bias[%channel_7] : memref<8xf32>
          %s7_bias_value = memref.load %bias[%channel_7] : memref<8xf32>
          %s7_offset = arith.muli %channel_7, %columns : index
          %s7_index = arith.addi %column_base, %s7_offset : index
          %s7_x = memref.load %input[%s7_index] : memref<1024xf32>
          %s7_pre0 = arith.divf %s7_x, %c_n32 : f32
          %s7_pre1 = arith.addf %s7_pre0, %s7_conv_bias_value : f32
          %s7_pre2 = arith.addf %s7_pre1, %s7_bias_value : f32
          %s7_shifted = arith.subf %s7_pre2, %maximum : f32
          %s7_e = math.exp %s7_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s7_y = arith.divf %s7_e, %sum : f32
          %s7_post0_negative = arith.cmpf ogt, %c_zero, %s7_y : f32
          %s7_post0_doubled = arith.mulf %s7_y, %c_two : f32
          %s7_post0_negated = arith.mulf %s7_y, %c_minus_two : f32
          %s7_post0_argument = arith.select %s7_post0_negative, %s7_post0_doubled, %s7_post0_negated : f32
          %s7_post0_exp = math.exp %s7_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s7_post0_numerator = arith.subf %c_one, %s7_post0_exp : f32
          %s7_post0_denominator = arith.addf %c_one, %s7_post0_exp : f32
          %s7_post0_quotient = arith.divf %s7_post0_numerator, %s7_post0_denominator : f32
          %s7_post0_flipped = arith.mulf %s7_post0_quotient, %c_minus_one : f32
          %s7_post0 = arith.select %s7_post0_negative, %s7_post0_flipped, %s7_post0_quotient : f32
          %s7_post1 = arith.mulf %s7_post0, %c_two : f32
          memref.store %s7_post1, %output[%s7_index] : memref<1024xf32>
        }
      }
      gpu.return
    }
  }
}
