module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @matrix_scalar(%input: memref<1073741824xf32>, %scalar: memref<1xf32>, %output: memref<1073741824xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %zero = arith.constant 0.0 : f32
      scf.for %i = %lower to %n step %step {
        %result = scf.for %lane = %lower to %step step %step iter_args(%acc = %zero) -> (f32) {
          %x = memref.load %input[%i] : memref<1073741824xf32>
          %s = memref.load %scalar[%lane] : memref<1xf32>
          %product = arith.mulf %x, %s : f32
          scf.yield %product : f32
        }
        memref.store %result, %output[%i] : memref<1073741824xf32>
      }
      gpu.return
    }
  }
}
