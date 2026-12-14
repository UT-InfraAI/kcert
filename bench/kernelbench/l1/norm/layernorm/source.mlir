module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @layernorm(%input: memref<10xf32>, %gamma: memref<5xf32>, %beta: memref<5xf32>, %output: memref<10xf32>, %batches: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 5 : index
      %initial = arith.constant 0.0 : f32
      %count_float = arith.constant 5.000000000e+00 : f32
      %one_float = arith.constant 1.0 : f32
      %minus_one = arith.constant -1.0 : f32
      %epsilon = arith.constant 1.000000e-05 : f32
      scf.for %batch = %zero to %batches step %one {
        %base = arith.muli %batch, %columns : index
        %sum = scf.for %r1 = %zero to %columns step %one iter_args(%mean_acc = %initial) -> (f32) {
          %idx1 = arith.addi %base, %r1 : index
          %x1 = memref.load %input[%idx1] : memref<10xf32>
          %mean_next = arith.addf %mean_acc, %x1 : f32
          scf.yield %mean_next : f32
        }
        %mean = arith.divf %sum, %count_float : f32
        %negative_mean = arith.mulf %mean, %minus_one : f32
        %variance_sum = scf.for %r2 = %zero to %columns step %one iter_args(%variance_acc = %initial) -> (f32) {
          %idx2 = arith.addi %base, %r2 : index
          %x2 = memref.load %input[%idx2] : memref<10xf32>
          %delta2 = arith.addf %x2, %negative_mean : f32
          %square = arith.mulf %delta2, %delta2 : f32
          %variance_next = arith.addf %variance_acc, %square : f32
          scf.yield %variance_next : f32
        }
        %variance = arith.divf %variance_sum, %count_float : f32
        %variance_epsilon = arith.addf %variance, %epsilon : f32
        %stddev = math.sqrt %variance_epsilon : f32
        %inverse_stddev = arith.divf %one_float, %stddev : f32
        scf.for %column = %zero to %columns step %one {
          %idx3 = arith.addi %base, %column : index
          %x3 = memref.load %input[%idx3] : memref<10xf32>
          %g = memref.load %gamma[%column] : memref<5xf32>
          %b = memref.load %beta[%column] : memref<5xf32>
          %delta3 = arith.addf %x3, %negative_mean : f32
          %normalized = arith.mulf %delta3, %inverse_stddev : f32
          %scaled = arith.mulf %normalized, %g : f32
          %shifted = arith.addf %scaled, %b : f32
          memref.store %shifted, %output[%idx3] : memref<10xf32>
        }
      }
      gpu.return
    }
  }
}
