module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @conv_max_pool(%input: memref<268435456xf32>, %conv_bias: memref<16xf32>, %output: memref<33554432xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %channels = arith.constant 16 : index
      %plane = arith.constant 131072 : index
      %positions = arith.constant 16384 : index
      %lanes = arith.constant 8 : index
      %pooled_h = arith.constant 1024 : index
      %window_h = arith.constant 4 : index
      %pitch_h = arith.constant 4096 : index
      %pooled_w = arith.constant 32 : index
      %window_w = arith.constant 2 : index
      %pitch_w = arith.constant 64 : index
      %step_d = arith.constant 2 : index
      %step_h = arith.constant 2 : index
      %step_w = arith.constant 2 : index
      %initial = arith.constant 0xFF800000 : f32
      scf.for %r = %zero to %rows step %one {
        %channel = arith.remui %r, %channels : index
        %base = arith.muli %r, %plane : index
        %out_base = arith.muli %r, %positions : index
        scf.for %position = %zero to %positions step %one {
          %conv_bias_value = memref.load %conv_bias[%channel] : memref<16xf32>
          %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
            %out_d = arith.divui %position, %pooled_h : index
            %out_rest_d = arith.remui %position, %pooled_h : index
            %lane_d = arith.divui %lane, %window_h : index
            %lane_rest_d = arith.remui %lane, %window_h : index
            %start_d = arith.muli %out_d, %step_d : index
            %in_d = arith.addi %start_d, %lane_d : index
            %out_h = arith.divui %out_rest_d, %pooled_w : index
            %out_rest_h = arith.remui %out_rest_d, %pooled_w : index
            %lane_h = arith.divui %lane_rest_d, %window_w : index
            %lane_rest_h = arith.remui %lane_rest_d, %window_w : index
            %start_h = arith.muli %out_h, %step_h : index
            %in_h = arith.addi %start_h, %lane_h : index
            %start_w = arith.muli %out_rest_h, %step_w : index
            %in_w = arith.addi %start_w, %lane_rest_h : index
            %off_d = arith.muli %in_d, %pitch_h : index
            %off_h = arith.muli %in_h, %pitch_w : index
            %sum_h = arith.addi %off_d, %off_h : index
            %sum_w = arith.addi %sum_h, %in_w : index
            %address = arith.addi %base, %sum_w : index
            %loaded = memref.load %input[%address] : memref<268435456xf32>
            %pre0 = arith.addf %loaded, %conv_bias_value : f32
            %acc_ordered = arith.cmpf ole, %acc, %acc : f32
            %keep_acc = arith.cmpf ole, %pre0, %acc : f32
            %picked = arith.select %keep_acc, %acc, %pre0 : f32
            %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
            %x_ordered = arith.cmpf ole, %pre0, %pre0 : f32
            %next = arith.select %x_ordered, %retain_nan, %pre0 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %position : index
          memref.store %folded, %output[%out_index] : memref<33554432xf32>
        }
      }
      gpu.return
    }
  }
}
