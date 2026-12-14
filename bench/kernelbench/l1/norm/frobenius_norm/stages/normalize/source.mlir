module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @frobenius_normalize(%x: memref<64xf32>, %norm: memref<1xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {
        %value = memref.load %x[%i] : memref<64xf32>
        %divisor = memref.load %norm[%lower] : memref<1xf32>
        %quotient = arith.divf %value, %divisor : f32
        memref.store %quotient, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
