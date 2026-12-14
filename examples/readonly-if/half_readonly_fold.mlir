module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @half_fold(%left: memref<16xf16>, %right: memref<16xf16>, %output: memref<1xf16>, %n: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %seed = arith.constant 0.0 : f16
      %has_work = arith.cmpi ne, %n, %zero : index
      %selected = scf.if %has_work -> (f16) {
        %sum = scf.for %k = %zero to %n step %one iter_args(%acc = %seed) -> (f16) {
          %x = memref.load %left[%k] : memref<16xf16>
          %y = memref.load %right[%k] : memref<16xf16>
          %next = math.fma %x, %y, %acc : f16
          scf.yield %next : f16
        }
        scf.yield %sum : f16
      } else {
        scf.yield %seed : f16
      }
      memref.store %selected, %output[%zero] : memref<1xf16>
      gpu.return
    }
  }
}
