module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1073741824xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %new_mean: memref<64xf32>, %new_var: memref<64xf32>, %y: memref<1073741824xf32>, %channels: index, %count: index) {
    %s1 = memref.alloc() : memref<1048576xf32>
    %s2 = memref.alloc() : memref<1048576xf32>
    %t1 = memref.alloc() : memref<65536xf32>
    %t2 = memref.alloc() : memref<65536xf32>
    %u1 = memref.alloc() : memref<4096xf32>
    %u2 = memref.alloc() : memref<4096xf32>
    %mean = memref.alloc() : memref<64xf32>
    %denom = memref.alloc() : memref<64xf32>
    func.call @batch_moments(%x, %s1, %s2, %channels) {kcert.stage = "moments"} : (memref<1073741824xf32>, memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @batch_combine1(%s1, %s2, %t1, %t2, %channels) {kcert.stage = "combine1"} : (memref<1048576xf32>, memref<1048576xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @batch_combine2(%t1, %t2, %u1, %u2, %channels) {kcert.stage = "combine2"} : (memref<65536xf32>, memref<65536xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @batch_stats(%x, %u1, %u2, %running_mean, %running_var, %mean, %denom, %new_mean, %new_var, %channels) {kcert.stage = "stats"} : (memref<1073741824xf32>, memref<4096xf32>, memref<4096xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @batch_normalize(%x, %mean, %denom, %y, %count) {kcert.stage = "normalize"} : (memref<1073741824xf32>, memref<64xf32>, memref<64xf32>, memref<1073741824xf32>, index) -> ()
    return
  }

  func.func @batch_moments(%x: memref<1073741824xf32>, %s1: memref<1048576xf32>, %s2: memref<1048576xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 128 : index
    %columns = arith.constant 2048 : index
    %packets = arith.constant 256 : index
    %owners = arith.constant 16384 : index
    %channel_count = arith.constant 64 : index
    %lanes = arith.constant 8 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %lane4 = arith.constant 4 : index
    %lane5 = arith.constant 5 : index
    %lane6 = arith.constant 6 : index
    %lane7 = arith.constant 7 : index
    %plane_pitch = arith.constant 262144 : index
    %initial = arith.constant 0.0 : f32
    scf.for %channel = %zero to %channels step %one {
      %out_base = arith.muli %channel, %owners : index
      %shift_index = arith.muli %channel, %plane_pitch : index
      scf.for %packet = %zero to %owners step %one {
        %sample = arith.divui %packet, %packets : index
        %column = arith.remui %packet, %packets : index
        %scaled = arith.muli %sample, %channel_count : index
        %plane = arith.addi %scaled, %channel : index
        %base = arith.muli %plane, %plane_pitch : index
        %first = arith.muli %column, %lanes : index
        %shift = memref.load %x[%shift_index] : memref<1073741824xf32>
        %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index0 = arith.addi %row_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %index4 = arith.addi %index0, %lane4 : index
          %index5 = arith.addi %index0, %lane5 : index
          %index6 = arith.addi %index0, %lane6 : index
          %index7 = arith.addi %index0, %lane7 : index
          %v0 = memref.load %x[%index0] : memref<1073741824xf32>
          %d0 = arith.subf %v0, %shift : f32
          %q0 = arith.mulf %d0, %d0 : f32
          %v1 = memref.load %x[%index1] : memref<1073741824xf32>
          %d1 = arith.subf %v1, %shift : f32
          %q1 = arith.mulf %d1, %d1 : f32
          %v2 = memref.load %x[%index2] : memref<1073741824xf32>
          %d2 = arith.subf %v2, %shift : f32
          %q2 = arith.mulf %d2, %d2 : f32
          %v3 = memref.load %x[%index3] : memref<1073741824xf32>
          %d3 = arith.subf %v3, %shift : f32
          %q3 = arith.mulf %d3, %d3 : f32
          %v4 = memref.load %x[%index4] : memref<1073741824xf32>
          %d4 = arith.subf %v4, %shift : f32
          %q4 = arith.mulf %d4, %d4 : f32
          %v5 = memref.load %x[%index5] : memref<1073741824xf32>
          %d5 = arith.subf %v5, %shift : f32
          %q5 = arith.mulf %d5, %d5 : f32
          %v6 = memref.load %x[%index6] : memref<1073741824xf32>
          %d6 = arith.subf %v6, %shift : f32
          %q6 = arith.mulf %d6, %d6 : f32
          %v7 = memref.load %x[%index7] : memref<1073741824xf32>
          %d7 = arith.subf %v7, %shift : f32
          %q7 = arith.mulf %d7, %d7 : f32
          %r0_0 = arith.addf %d0, %d1 : f32
          %r0_1 = arith.addf %d2, %d3 : f32
          %r0_2 = arith.addf %d4, %d5 : f32
          %r0_3 = arith.addf %d6, %d7 : f32
          %r1_0 = arith.addf %r0_0, %r0_1 : f32
          %r1_1 = arith.addf %r0_2, %r0_3 : f32
          %r2_0 = arith.addf %r1_0, %r1_1 : f32
          %w0_0 = arith.addf %q0, %q1 : f32
          %w0_1 = arith.addf %q2, %q3 : f32
          %w0_2 = arith.addf %q4, %q5 : f32
          %w0_3 = arith.addf %q6, %q7 : f32
          %w1_0 = arith.addf %w0_0, %w0_1 : f32
          %w1_1 = arith.addf %w0_2, %w0_3 : f32
          %w2_0 = arith.addf %w1_0, %w1_1 : f32
          %a_next = arith.addf %a, %r2_0 : f32
          %b_next = arith.addf %b, %w2_0 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %packet : index
        memref.store %t1, %s1[%out_index] : memref<1048576xf32>
        memref.store %t2, %s2[%out_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @batch_combine1(%s1: memref<1048576xf32>, %s2: memref<1048576xf32>, %t1: memref<65536xf32>, %t2: memref<65536xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 16 : index
    %columns = arith.constant 1024 : index
    %channel_pitch = arith.constant 16384 : index
    %initial = arith.constant 0.0 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %channel_pitch : index
      %out_base = arith.muli %channel, %columns : index
      scf.for %column = %zero to %columns step %one {
        %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %p1 = memref.load %s1[%index] : memref<1048576xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %s2[%index] : memref<1048576xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %u1, %t1[%out_index] : memref<65536xf32>
        memref.store %u2, %t2[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @batch_combine2(%s1: memref<65536xf32>, %s2: memref<65536xf32>, %t1: memref<4096xf32>, %t2: memref<4096xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 16 : index
    %columns = arith.constant 64 : index
    %channel_pitch = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %channel_pitch : index
      %out_base = arith.muli %channel, %columns : index
      scf.for %column = %zero to %columns step %one {
        %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %p1 = memref.load %s1[%index] : memref<65536xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %s2[%index] : memref<65536xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %u1, %t1[%out_index] : memref<4096xf32>
        memref.store %u2, %t2[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @batch_stats(%x: memref<1073741824xf32>, %t1: memref<4096xf32>, %t2: memref<4096xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %mean: memref<64xf32>, %denom: memref<64xf32>, %new_mean: memref<64xf32>, %new_var: memref<64xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %plane_pitch = arith.constant 262144 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 16777216.0 : f32
    %degrees = arith.constant 16777215.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %columns : index
      %first = arith.muli %channel, %plane_pitch : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %x[%first] : memref<1073741824xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<4096xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<4096xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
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
        %old_mean = memref.load %running_mean[%out_index] : memref<64xf32>
        %old_var = memref.load %running_var[%out_index] : memref<64xf32>
        %kept_mean = arith.mulf %old_mean, %keep : f32
        %moved_mean = arith.mulf %average, %momentum : f32
        %updated_mean = arith.addf %kept_mean, %moved_mean : f32
        %total = arith.mulf %variance, %count : f32
        %unbiased = arith.divf %total, %degrees : f32
        %kept_var = arith.mulf %old_var, %keep : f32
        %moved_var = arith.mulf %unbiased, %momentum : f32
        %updated_var = arith.addf %kept_var, %moved_var : f32
        memref.store %average, %mean[%out_index] : memref<64xf32>
        memref.store %root, %denom[%out_index] : memref<64xf32>
        memref.store %updated_mean, %new_mean[%out_index] : memref<64xf32>
        memref.store %updated_var, %new_var[%out_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @batch_normalize(%x: memref<1073741824xf32>, %mean: memref<64xf32>, %denom: memref<64xf32>, %y: memref<1073741824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane_pitch = arith.constant 262144 : index
    %channel_count = arith.constant 64 : index
    scf.for %index = %zero to %count step %one {
      %plane = arith.divui %index, %plane_pitch : index
      %channel = arith.remui %plane, %channel_count : index
      %center = memref.load %mean[%channel] : memref<64xf32>
      %scale = memref.load %denom[%channel] : memref<64xf32>
      %v = memref.load %x[%index] : memref<1073741824xf32>
      %difference = arith.subf %v, %center : f32
      %normalized = arith.divf %difference, %scale : f32
      memref.store %normalized, %y[%index] : memref<1073741824xf32>
    } {kcert.id = "elem"}
    return
  }
}
