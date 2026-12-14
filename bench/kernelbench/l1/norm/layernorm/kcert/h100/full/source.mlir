module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<4194304xf32>, %b: memref<4194304xf32>, %y: memref<67108864xf32>, %slices: index, %count: index) {
    %s1 = memref.alloc() : memref<524288xf32>
    %s2 = memref.alloc() : memref<524288xf32>
    %t1 = memref.alloc() : memref<32768xf32>
    %t2 = memref.alloc() : memref<32768xf32>
    %r1 = memref.alloc() : memref<1024xf32>
    %r2 = memref.alloc() : memref<1024xf32>
    %mean = memref.alloc() : memref<16xf32>
    %denom = memref.alloc() : memref<16xf32>
    func.call @layer_moments(%x, %s1, %s2, %slices) {kcert.stage = "moments"} : (memref<67108864xf32>, memref<524288xf32>, memref<524288xf32>, index) -> ()
    func.call @layer_combine(%s1, %s2, %t1, %t2, %slices) {kcert.stage = "combine"} : (memref<524288xf32>, memref<524288xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @layer_merge(%t1, %t2, %r1, %r2, %slices) {kcert.stage = "merge"} : (memref<32768xf32>, memref<32768xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @layer_stats(%x, %r1, %r2, %mean, %denom, %slices) {kcert.stage = "stats"} : (memref<67108864xf32>, memref<1024xf32>, memref<1024xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @layer_normalize(%x, %w, %b, %mean, %denom, %y, %count) {kcert.stage = "normalize"} : (memref<67108864xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<16xf32>, memref<16xf32>, memref<67108864xf32>, index) -> ()
    return
  }

  func.func @layer_moments(%x: memref<67108864xf32>, %s1: memref<524288xf32>, %s2: memref<524288xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 32 : index
    %columns = arith.constant 131072 : index
    %packets = arith.constant 32768 : index
    %lanes = arith.constant 4 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %slice_pitch = arith.constant 4194304 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %slice_pitch : index
      %out_base = arith.muli %slice, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %shift = memref.load %x[%base] : memref<67108864xf32>
        %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index0 = arith.addi %row_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %v0 = memref.load %x[%index0] : memref<67108864xf32>
          %d0 = arith.subf %v0, %shift : f32
          %a0 = arith.addf %a, %d0 : f32
          %q0 = arith.mulf %d0, %d0 : f32
          %b0 = arith.addf %b, %q0 : f32
          %v1 = memref.load %x[%index1] : memref<67108864xf32>
          %d1 = arith.subf %v1, %shift : f32
          %a1 = arith.addf %a0, %d1 : f32
          %q1 = arith.mulf %d1, %d1 : f32
          %b1 = arith.addf %b0, %q1 : f32
          %v2 = memref.load %x[%index2] : memref<67108864xf32>
          %d2 = arith.subf %v2, %shift : f32
          %a2 = arith.addf %a1, %d2 : f32
          %q2 = arith.mulf %d2, %d2 : f32
          %b2 = arith.addf %b1, %q2 : f32
          %v3 = memref.load %x[%index3] : memref<67108864xf32>
          %d3 = arith.subf %v3, %shift : f32
          %a_next = arith.addf %a2, %d3 : f32
          %q3 = arith.mulf %d3, %d3 : f32
          %b_next = arith.addf %b2, %q3 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %t1, %s1[%out_index] : memref<524288xf32>
        memref.store %t2, %s2[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @layer_combine(%s1: memref<524288xf32>, %s2: memref<524288xf32>, %t1: memref<32768xf32>, %t2: memref<32768xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 16 : index
    %columns = arith.constant 2048 : index
    %slice_pitch = arith.constant 32768 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %slice_pitch : index
      %out_base = arith.muli %slice, %columns : index
      scf.for %column = %zero to %columns step %one {
        %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %p1 = memref.load %s1[%index] : memref<524288xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %s2[%index] : memref<524288xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %u1, %t1[%out_index] : memref<32768xf32>
        memref.store %u2, %t2[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @layer_merge(%s1: memref<32768xf32>, %s2: memref<32768xf32>, %t1: memref<1024xf32>, %t2: memref<1024xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 32 : index
    %columns = arith.constant 64 : index
    %slice_pitch = arith.constant 2048 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %slice_pitch : index
      %out_base = arith.muli %slice, %columns : index
      scf.for %column = %zero to %columns step %one {
        %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %p1 = memref.load %s1[%index] : memref<32768xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %s2[%index] : memref<32768xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %u1, %t1[%out_index] : memref<1024xf32>
        memref.store %u2, %t2[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @layer_stats(%x: memref<67108864xf32>, %t1: memref<1024xf32>, %t2: memref<1024xf32>, %mean: memref<16xf32>, %denom: memref<16xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %slice_pitch = arith.constant 4194304 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 4194304.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %columns : index
      %first = arith.muli %slice, %slice_pitch : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %x[%first] : memref<67108864xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<1024xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1024xf32>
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
        %out_index = arith.addi %slice, %slot : index
        memref.store %average, %mean[%out_index] : memref<16xf32>
        memref.store %root, %denom[%out_index] : memref<16xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @layer_normalize(%x: memref<67108864xf32>, %w: memref<4194304xf32>, %b: memref<4194304xf32>, %mean: memref<16xf32>, %denom: memref<16xf32>, %y: memref<67108864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slice_pitch = arith.constant 4194304 : index
    scf.for %index = %zero to %count step %one {
      %slice = arith.divui %index, %slice_pitch : index
      %element = arith.remui %index, %slice_pitch : index
      %center = memref.load %mean[%slice] : memref<16xf32>
      %scale = memref.load %denom[%slice] : memref<16xf32>
      %gain = memref.load %w[%element] : memref<4194304xf32>
      %offset = memref.load %b[%element] : memref<4194304xf32>
      %v = memref.load %x[%index] : memref<67108864xf32>
      %difference = arith.subf %v, %center : f32
      %normalized = arith.divf %difference, %scale : f32
      %scaled = arith.mulf %normalized, %gain : f32
      %shifted = arith.addf %scaled, %offset : f32
      memref.store %shifted, %y[%index] : memref<67108864xf32>
    } {kcert.id = "elem"}
    return
  }
}
