module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @rowsum_final(%rowsum_p: memref<4194304xf32>, %rowmax: memref<16384xf32>, %out: memref<16384xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c8192 = arith.constant 8192 : index
      %c256 = arith.constant 256 : index
      %c32 = arith.constant 32 : index
      %f00000000 = arith.constant 0x00000000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c8192 : index
        %out_base = arith.muli %o, %c32 : index
        scf.for %j = %zero to %c32 step %one {
          %jq = arith.muli %j, %c256 : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
            %kq = arith.muli %k, %one : index
            %element = arith.addi %first, %kq : index
            %x1 = memref.load %rowsum_p[%element] : memref<4194304xf32>
            %next = arith.addf %acc, %x1 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          %st_log = math.log %total {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %st_max = memref.load %rowmax[%out_index] : memref<16384xf32>
          %st_lse = arith.addf %st_log, %st_max : f32
          memref.store %st_lse, %out[%out_index] : memref<16384xf32>
        }
      }
      gpu.return
    }
  }
}
