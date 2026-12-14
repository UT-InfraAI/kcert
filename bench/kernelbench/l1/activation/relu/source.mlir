module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @relu_scalar(%input: memref<?xf32>, %output: memref<?xf32>, %n: index) kernel {
      %block = gpu.block_id x
      %thread = gpu.thread_id x
      %width = gpu.block_dim x
      %base = arith.muli %block, %width : index
      %i = arith.addi %base, %thread : index
      %inside = arith.cmpi ult, %i, %n : index
      scf.if %inside {
        %x = memref.load %input[%i] : memref<?xf32>
        %zero = arith.constant 0.0 : f32
        %nonpositive = arith.cmpf ole, %x, %zero : f32
        %result = arith.select %nonpositive, %zero, %x : f32
        memref.store %result, %output[%i] : memref<?xf32>
      }
      gpu.return
    }
  }
}
