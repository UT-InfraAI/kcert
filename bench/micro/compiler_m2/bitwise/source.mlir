module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @bitwise(%input: memref<4xi32>, %output: memref<4xi32>, %mask: i32, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<4xi32>
        %y = arith.xori %x, %mask : i32
        memref.store %y, %output[%i] : memref<4xi32>
      }
      gpu.return
    }
  }
}
