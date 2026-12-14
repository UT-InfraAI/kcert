module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @channel_softmax(%input: memref<1024xf32>, %conv_bias: memref<8xf32>, %output: memref<1024xf32>, %rows: index) kernel {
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
      scf.for %r = %zero to %rows step %one {
        %base = arith.muli %r, %row_stride : index
        scf.for %column = %zero to %columns step %one {
          %column_base = arith.addi %base, %column : index
          %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
            %conv_bias_value = memref.load %conv_bias[%k] : memref<8xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<1024xf32>
            %pre0 = arith.addf %x, %conv_bias_value : f32
            %greater = arith.cmpf ogt, %pre0, %running_max : f32
            %unordered = arith.cmpf uno, %pre0, %pre0 : f32
            %ordered_max = arith.select %greater, %pre0, %running_max : f32
            %next_max = arith.select %unordered, %pre0, %ordered_max : f32
            scf.yield %next_max : f32
          }
          %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
            %conv_bias_value = memref.load %conv_bias[%k] : memref<8xf32>
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<1024xf32>
            %pre0 = arith.addf %x, %conv_bias_value : f32
            %shifted = arith.subf %pre0, %maximum : f32
            %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %next_sum = arith.addf %running_sum, %exponential : f32
            scf.yield %next_sum : f32
          }
          %s0_conv_bias_value = memref.load %conv_bias[%channel_0] : memref<8xf32>
          %s0_offset = arith.muli %channel_0, %columns : index
          %s0_index = arith.addi %column_base, %s0_offset : index
          %s0_x = memref.load %input[%s0_index] : memref<1024xf32>
          %s0_pre0 = arith.addf %s0_x, %s0_conv_bias_value : f32
          %s0_shifted = arith.subf %s0_pre0, %maximum : f32
          %s0_e = math.exp %s0_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s0_y = arith.divf %s0_e, %sum : f32
          memref.store %s0_y, %output[%s0_index] : memref<1024xf32>
          %s1_conv_bias_value = memref.load %conv_bias[%channel_1] : memref<8xf32>
          %s1_offset = arith.muli %channel_1, %columns : index
          %s1_index = arith.addi %column_base, %s1_offset : index
          %s1_x = memref.load %input[%s1_index] : memref<1024xf32>
          %s1_pre0 = arith.addf %s1_x, %s1_conv_bias_value : f32
          %s1_shifted = arith.subf %s1_pre0, %maximum : f32
          %s1_e = math.exp %s1_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s1_y = arith.divf %s1_e, %sum : f32
          memref.store %s1_y, %output[%s1_index] : memref<1024xf32>
          %s2_conv_bias_value = memref.load %conv_bias[%channel_2] : memref<8xf32>
          %s2_offset = arith.muli %channel_2, %columns : index
          %s2_index = arith.addi %column_base, %s2_offset : index
          %s2_x = memref.load %input[%s2_index] : memref<1024xf32>
          %s2_pre0 = arith.addf %s2_x, %s2_conv_bias_value : f32
          %s2_shifted = arith.subf %s2_pre0, %maximum : f32
          %s2_e = math.exp %s2_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s2_y = arith.divf %s2_e, %sum : f32
          memref.store %s2_y, %output[%s2_index] : memref<1024xf32>
          %s3_conv_bias_value = memref.load %conv_bias[%channel_3] : memref<8xf32>
          %s3_offset = arith.muli %channel_3, %columns : index
          %s3_index = arith.addi %column_base, %s3_offset : index
          %s3_x = memref.load %input[%s3_index] : memref<1024xf32>
          %s3_pre0 = arith.addf %s3_x, %s3_conv_bias_value : f32
          %s3_shifted = arith.subf %s3_pre0, %maximum : f32
          %s3_e = math.exp %s3_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s3_y = arith.divf %s3_e, %sum : f32
          memref.store %s3_y, %output[%s3_index] : memref<1024xf32>
          %s4_conv_bias_value = memref.load %conv_bias[%channel_4] : memref<8xf32>
          %s4_offset = arith.muli %channel_4, %columns : index
          %s4_index = arith.addi %column_base, %s4_offset : index
          %s4_x = memref.load %input[%s4_index] : memref<1024xf32>
          %s4_pre0 = arith.addf %s4_x, %s4_conv_bias_value : f32
          %s4_shifted = arith.subf %s4_pre0, %maximum : f32
          %s4_e = math.exp %s4_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s4_y = arith.divf %s4_e, %sum : f32
          memref.store %s4_y, %output[%s4_index] : memref<1024xf32>
          %s5_conv_bias_value = memref.load %conv_bias[%channel_5] : memref<8xf32>
          %s5_offset = arith.muli %channel_5, %columns : index
          %s5_index = arith.addi %column_base, %s5_offset : index
          %s5_x = memref.load %input[%s5_index] : memref<1024xf32>
          %s5_pre0 = arith.addf %s5_x, %s5_conv_bias_value : f32
          %s5_shifted = arith.subf %s5_pre0, %maximum : f32
          %s5_e = math.exp %s5_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s5_y = arith.divf %s5_e, %sum : f32
          memref.store %s5_y, %output[%s5_index] : memref<1024xf32>
          %s6_conv_bias_value = memref.load %conv_bias[%channel_6] : memref<8xf32>
          %s6_offset = arith.muli %channel_6, %columns : index
          %s6_index = arith.addi %column_base, %s6_offset : index
          %s6_x = memref.load %input[%s6_index] : memref<1024xf32>
          %s6_pre0 = arith.addf %s6_x, %s6_conv_bias_value : f32
          %s6_shifted = arith.subf %s6_pre0, %maximum : f32
          %s6_e = math.exp %s6_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s6_y = arith.divf %s6_e, %sum : f32
          memref.store %s6_y, %output[%s6_index] : memref<1024xf32>
          %s7_conv_bias_value = memref.load %conv_bias[%channel_7] : memref<8xf32>
          %s7_offset = arith.muli %channel_7, %columns : index
          %s7_index = arith.addi %column_base, %s7_offset : index
          %s7_x = memref.load %input[%s7_index] : memref<1024xf32>
          %s7_pre0 = arith.addf %s7_x, %s7_conv_bias_value : f32
          %s7_shifted = arith.subf %s7_pre0, %maximum : f32
          %s7_e = math.exp %s7_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %s7_y = arith.divf %s7_e, %sum : f32
          memref.store %s7_y, %output[%s7_index] : memref<1024xf32>
        }
      }
      gpu.return
    }
  }
}
