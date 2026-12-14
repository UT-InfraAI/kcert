module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @instance_stats(%x: memref<96xf32>, %t1: memref<3xf32>, %t2: memref<3xf32>, %mean: memref<3xf32>, %denom: memref<3xf32>, %planes: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 1 : index
      %plane_pitch = arith.constant 32 : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant 32.0 : f32
      %negative_unit = arith.constant -1.0 : f32
      %epsilon = arith.constant 0x3727C5AC : f32
      scf.for %plane = %zero to %planes step %one {
        %base = arith.muli %plane, %columns : index
        %first = arith.muli %plane, %plane_pitch : index
        scf.for %slot = %zero to %one step %one {
          %shift = memref.load %x[%first] : memref<96xf32>
          %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
            %row_index = arith.addi %base, %column : index
            %index = arith.addi %row_index, %slot : index
            %p1 = memref.load %t1[%index] : memref<3xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %t2[%index] : memref<3xf32>
            %b_next = arith.addf %b, %p2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }
          %m1 = arith.divf %u1, %count : f32
          %second = arith.divf %u2, %count : f32
          %square = arith.mulf %m1, %m1 : f32
          %negated = arith.mulf %square, %negative_unit : f32
          %raw = arith.addf %second, %negated : f32
          %nonpositive = arith.cmpf ole, %raw, %initial : f32
          %variance = arith.select %nonpositive, %initial, %raw : f32
          %shifted = arith.addf %variance, %epsilon : f32
          %root = math.sqrt %shifted : f32
          %average = arith.addf %shift, %m1 : f32
          %out_index = arith.addi %plane, %slot : index
          memref.store %average, %mean[%out_index] : memref<3xf32>
          memref.store %root, %denom[%out_index] : memref<3xf32>
        }
      }
      gpu.return
    }
  }
}
