module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @exp_minimal(%input: memref<4xf32>, %output: memref<4xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<4xf32>
        %y = math.exp %x : f32
        memref.store %y, %output[%i] : memref<4xf32>
      }
      gpu.return
    }
  }
}
