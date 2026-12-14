module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @choose(%left: memref<1xi32>, %right: memref<1xi32>, %output: memref<1xi32>, %choice: i1) kernel {
      %zero = arith.constant 0 : index
      %selected = scf.if %choice -> (i32) {
        %loaded = memref.load %left[%zero] : memref<1xi32>
        scf.yield %loaded : i32
      } else {
        %loaded = memref.load %right[%zero] : memref<1xi32>
        scf.yield %loaded : i32
      }
      memref.store %selected, %output[%zero] : memref<1xi32>
      gpu.return
    }
  }
}
