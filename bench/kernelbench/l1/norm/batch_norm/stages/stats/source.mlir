module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @batch_stats(%x: memref<192xf32>, %t1: memref<6xf32>, %t2: memref<6xf32>, %running_mean: memref<3xf32>, %running_var: memref<3xf32>, %mean: memref<3xf32>, %denom: memref<3xf32>, %new_mean: memref<3xf32>, %new_var: memref<3xf32>, %channels: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 2 : index
      %plane_pitch = arith.constant 32 : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant 64.0 : f32
      %degrees = arith.constant 63.0 : f32
      %epsilon = arith.constant 0x3727C5AC : f32
      %momentum = arith.constant 0x3DCCCCCD : f32
      %keep = arith.constant 0x3F666666 : f32
      scf.for %channel = %zero to %channels step %one {
        %base = arith.muli %channel, %columns : index
        %first = arith.muli %channel, %plane_pitch : index
        scf.for %slot = %zero to %one step %one {
          %shift = memref.load %x[%first] : memref<192xf32>
          %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
            %row_index = arith.addi %base, %column : index
            %index = arith.addi %row_index, %slot : index
            %p1 = memref.load %t1[%index] : memref<6xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %t2[%index] : memref<6xf32>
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
          %out_index = arith.addi %channel, %slot : index
          %old_mean = memref.load %running_mean[%out_index] : memref<3xf32>
          %old_var = memref.load %running_var[%out_index] : memref<3xf32>
          %kept_mean = arith.mulf %old_mean, %keep : f32
          %moved_mean = arith.mulf %average, %momentum : f32
          %updated_mean = arith.addf %kept_mean, %moved_mean : f32
          %total = arith.mulf %variance, %count : f32
          %unbiased = arith.divf %total, %degrees : f32
          %kept_var = arith.mulf %old_var, %keep : f32
          %moved_var = arith.mulf %unbiased, %momentum : f32
          %updated_var = arith.addf %kept_var, %moved_var : f32
          memref.store %average, %mean[%out_index] : memref<3xf32>
          memref.store %root, %denom[%out_index] : memref<3xf32>
          memref.store %updated_mean, %new_mean[%out_index] : memref<3xf32>
          memref.store %updated_var, %new_var[%out_index] : memref<3xf32>
        }
      }
      gpu.return
    }
  }
}
