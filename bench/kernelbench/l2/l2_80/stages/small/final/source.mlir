module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @final(%partial: memref<128xf32>, %out: memref<16xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c128 = arith.constant 128 : index
      %c8 = arith.constant 8 : index
      %c16 = arith.constant 16 : index
      %fff800000 = arith.constant 0xFF800000 : f32
      %f3f800000 = arith.constant 0x3F800000 : f32
      %f3f3504f3 = arith.constant 0x3F3504F3 : f32
      %f3f000000 = arith.constant 0x3F000000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c128 : index
        %out_base = arith.muli %o, %c16 : index
        scf.for %j = %zero to %c16 step %one {
          %jq = arith.muli %j, %c8 : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c8 step %one iter_args(%acc = %fff800000) -> (f32) {
            %kq = arith.muli %k, %one : index
            %element = arith.addi %first, %kq : index
            %x1 = memref.load %partial[%element] : memref<128xf32>
            %keep = arith.cmpf ole, %x1, %acc : f32
            %next = arith.select %keep, %acc, %x1 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          %v2 = arith.divf %total, %f3f800000 : f32
          %v3 = arith.subf %total, %v2 : f32
          %z4 = arith.mulf %v3, %f3f3504f3 : f32
          %erf5 = math.erf %z4 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
          %h6 = arith.mulf %v3, %f3f000000 : f32
          %w7 = arith.addf %f3f800000, %erf5 : f32
          %g8 = arith.mulf %h6, %w7 : f32
          memref.store %g8, %out[%out_index] : memref<16xf32>
        }
      }
      gpu.return
    }
  }
}
