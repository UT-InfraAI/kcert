module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @scaled_add(%a: memref<4xi32>, %b: memref<4xi32>, %c: memref<4xi32>, %s: i32, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {
        %x = memref.load %a[%i] : memref<4xi32>
        %product = arith.muli %x, %s : i32
        %z = memref.load %b[%i] : memref<4xi32>
        %y = arith.addi %product, %z : i32
        memref.store %y, %c[%i] : memref<4xi32>
      }
      gpu.return
    }
  }
}
