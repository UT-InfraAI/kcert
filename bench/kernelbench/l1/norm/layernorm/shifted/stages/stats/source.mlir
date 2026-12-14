module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @layer_stats(%x: memref<128xf32>, %t1: memref<2xf32>, %t2: memref<2xf32>, %mean: memref<2xf32>, %denom: memref<2xf32>, %slices: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 1 : index
      %slice_pitch = arith.constant 64 : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant 64.0 : f32
      %epsilon = arith.constant 0x3727C5AC : f32
      scf.for %slice = %zero to %slices step %one {
        %base = arith.muli %slice, %columns : index
        %first = arith.muli %slice, %slice_pitch : index
        scf.for %slot = %zero to %one step %one {
          %shift = memref.load %x[%first] : memref<128xf32>
          %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
            %row_index = arith.addi %base, %column : index
            %index = arith.addi %row_index, %slot : index
            %p1 = memref.load %t1[%index] : memref<2xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %t2[%index] : memref<2xf32>
            %b_next = arith.addf %b, %p2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }
          %m1 = arith.divf %u1, %count : f32
          %second = arith.divf %u2, %count : f32
          %square = arith.mulf %m1, %m1 : f32
          %raw = arith.subf %second, %square : f32
          %nonpositive = arith.cmpf ole, %raw, %initial : f32
          %variance = arith.select %nonpositive, %initial, %raw : f32
          %shifted = arith.addf %variance, %epsilon : f32
          %root = math.sqrt %shifted : f32
          %average = arith.addf %shift, %m1 : f32
          %out_index = arith.addi %slice, %slot : index
          memref.store %average, %mean[%out_index] : memref<2xf32>
          memref.store %root, %denom[%out_index] : memref<2xf32>
        }
      }
      gpu.return
    }
  }
}
