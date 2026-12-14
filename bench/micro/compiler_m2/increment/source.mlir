module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @increment(%input: memref<4xi32>, %output: memref<4xi32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %one = arith.constant 1 : i32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<4xi32>
        %y = arith.addi %x, %one : i32
        memref.store %y, %output[%i] : memref<4xi32>
      }
      gpu.return
    }
  }
}
