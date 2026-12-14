module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @rmsnorm(%input: memref<40xf32>, %output: memref<40xf32>, %batches: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %features = arith.constant 4 : index
      %columns = arith.constant 5 : index
      %batch_pitch = arith.constant 20 : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant 0x40800000 : f32
      %eps = arith.constant 0x3727C5AC : f32
      %feature_offset_1 = arith.constant 5 : index
      %feature_offset_2 = arith.constant 10 : index
      %feature_offset_3 = arith.constant 15 : index
      scf.for %batch = %zero to %batches step %one {
        %base = arith.muli %batch, %batch_pitch : index
        scf.for %column = %zero to %columns step %one {
          %total = scf.for %feature = %zero to %features step %one iter_args(%acc = %initial) -> (f32) {
            %offset = arith.muli %feature, %columns : index
            %feature_base = arith.addi %base, %offset : index
            %index = arith.addi %feature_base, %column : index
            %x = memref.load %input[%index] : memref<40xf32>
            %square = arith.mulf %x, %x : f32
            %next = arith.addf %acc, %square : f32
            scf.yield %next : f32
          }
          %mean = arith.divf %total, %count : f32
          %shifted = arith.addf %mean, %eps : f32
          %rms = math.sqrt %shifted : f32
          %index_0 = arith.addi %base, %column : index
          %value_0 = memref.load %input[%index_0] : memref<40xf32>
          %normalized_0 = arith.divf %value_0, %rms : f32
          memref.store %normalized_0, %output[%index_0] : memref<40xf32>
          %feature_base_1 = arith.addi %base, %feature_offset_1 : index
          %index_1 = arith.addi %feature_base_1, %column : index
          %value_1 = memref.load %input[%index_1] : memref<40xf32>
          %normalized_1 = arith.divf %value_1, %rms : f32
          memref.store %normalized_1, %output[%index_1] : memref<40xf32>
          %feature_base_2 = arith.addi %base, %feature_offset_2 : index
          %index_2 = arith.addi %feature_base_2, %column : index
          %value_2 = memref.load %input[%index_2] : memref<40xf32>
          %normalized_2 = arith.divf %value_2, %rms : f32
          memref.store %normalized_2, %output[%index_2] : memref<40xf32>
          %feature_base_3 = arith.addi %base, %feature_offset_3 : index
          %index_3 = arith.addi %feature_base_3, %column : index
          %value_3 = memref.load %input[%index_3] : memref<40xf32>
          %normalized_3 = arith.divf %value_3, %rms : f32
          memref.store %normalized_3, %output[%index_3] : memref<40xf32>
        }
      }
      gpu.return
    }
  }
}
