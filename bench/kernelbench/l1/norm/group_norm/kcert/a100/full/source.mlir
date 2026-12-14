module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1879048192xf32>, %w: memref<64xf32>, %b: memref<64xf32>, %y: memref<1879048192xf32>, %slices: index, %count: index) {
    %s1 = memref.alloc() : memref<7340032xf32>
    %s2 = memref.alloc() : memref<7340032xf32>
    %t1 = memref.alloc() : memref<229376xf32>
    %t2 = memref.alloc() : memref<229376xf32>
    %u1 = memref.alloc() : memref<14336xf32>
    %u2 = memref.alloc() : memref<14336xf32>
    %mean = memref.alloc() : memref<896xf32>
    %denom = memref.alloc() : memref<896xf32>
    func.call @group_moments(%x, %s1, %s2, %slices) {kcert.stage = "moments"} : (memref<1879048192xf32>, memref<7340032xf32>, memref<7340032xf32>, index) -> ()
    func.call @group_combine(%s1, %s2, %t1, %t2, %slices) {kcert.stage = "combine"} : (memref<7340032xf32>, memref<7340032xf32>, memref<229376xf32>, memref<229376xf32>, index) -> ()
    func.call @group_merge(%t1, %t2, %u1, %u2, %slices) {kcert.stage = "merge"} : (memref<229376xf32>, memref<229376xf32>, memref<14336xf32>, memref<14336xf32>, index) -> ()
    func.call @group_stats(%x, %u1, %u2, %mean, %denom, %slices) {kcert.stage = "stats"} : (memref<1879048192xf32>, memref<14336xf32>, memref<14336xf32>, memref<896xf32>, memref<896xf32>, index) -> ()
    func.call @group_normalize(%x, %w, %b, %mean, %denom, %y, %count) {kcert.stage = "normalize"} : (memref<1879048192xf32>, memref<64xf32>, memref<64xf32>, memref<896xf32>, memref<896xf32>, memref<1879048192xf32>, index) -> ()
    return
  }

  func.func @group_moments(%x: memref<1879048192xf32>, %s1: memref<7340032xf32>, %s2: memref<7340032xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 64 : index
    %columns = arith.constant 32768 : index
    %packets = arith.constant 8192 : index
    %lanes = arith.constant 4 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %slice_pitch = arith.constant 2097152 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %slice_pitch : index
      %out_base = arith.muli %slice, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %shift = memref.load %x[%base] : memref<1879048192xf32>
        %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index0 = arith.addi %row_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %v0 = memref.load %x[%index0] : memref<1879048192xf32>
          %d0 = arith.subf %v0, %shift : f32
          %a0 = arith.addf %a, %d0 : f32
          %q0 = arith.mulf %d0, %d0 : f32
          %b0 = arith.addf %b, %q0 : f32
          %v1 = memref.load %x[%index1] : memref<1879048192xf32>
          %d1 = arith.subf %v1, %shift : f32
          %a1 = arith.addf %a0, %d1 : f32
          %q1 = arith.mulf %d1, %d1 : f32
          %b1 = arith.addf %b0, %q1 : f32
          %v2 = memref.load %x[%index2] : memref<1879048192xf32>
          %d2 = arith.subf %v2, %shift : f32
          %a2 = arith.addf %a1, %d2 : f32
          %q2 = arith.mulf %d2, %d2 : f32
          %b2 = arith.addf %b1, %q2 : f32
          %v3 = memref.load %x[%index3] : memref<1879048192xf32>
          %d3 = arith.subf %v3, %shift : f32
          %a_next = arith.addf %a2, %d3 : f32
          %q3 = arith.mulf %d3, %d3 : f32
          %b_next = arith.addf %b2, %q3 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %t1, %s1[%out_index] : memref<7340032xf32>
        memref.store %t2, %s2[%out_index] : memref<7340032xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @group_combine(%s1: memref<7340032xf32>, %s2: memref<7340032xf32>, %t1: memref<229376xf32>, %t2: memref<229376xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 32 : index
    %columns = arith.constant 256 : index
    %slice_pitch = arith.constant 8192 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %slice_pitch : index
      %out_base = arith.muli %slice, %columns : index
      scf.for %column = %zero to %columns step %one {
        %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %p1 = memref.load %s1[%index] : memref<7340032xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %s2[%index] : memref<7340032xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %u1, %t1[%out_index] : memref<229376xf32>
        memref.store %u2, %t2[%out_index] : memref<229376xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @group_merge(%s1: memref<229376xf32>, %s2: memref<229376xf32>, %t1: memref<14336xf32>, %t2: memref<14336xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 16 : index
    %columns = arith.constant 16 : index
    %slice_pitch = arith.constant 256 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %slice_pitch : index
      %out_base = arith.muli %slice, %columns : index
      scf.for %column = %zero to %columns step %one {
        %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %p1 = memref.load %s1[%index] : memref<229376xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %s2[%index] : memref<229376xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %u1, %t1[%out_index] : memref<14336xf32>
        memref.store %u2, %t2[%out_index] : memref<14336xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @group_stats(%x: memref<1879048192xf32>, %t1: memref<14336xf32>, %t2: memref<14336xf32>, %mean: memref<896xf32>, %denom: memref<896xf32>, %slices: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 16 : index
    %slice_pitch = arith.constant 2097152 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 2097152.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %slice = %zero to %slices step %one {
      %base = arith.muli %slice, %columns : index
      %first = arith.muli %slice, %slice_pitch : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %x[%first] : memref<1879048192xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<14336xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<14336xf32>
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
        memref.store %average, %mean[%out_index] : memref<896xf32>
        memref.store %root, %denom[%out_index] : memref<896xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @group_normalize(%x: memref<1879048192xf32>, %w: memref<64xf32>, %b: memref<64xf32>, %mean: memref<896xf32>, %denom: memref<896xf32>, %y: memref<1879048192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slice_pitch = arith.constant 2097152 : index
    %plane_pitch = arith.constant 262144 : index
    %channels = arith.constant 64 : index
    scf.for %index = %zero to %count step %one {
      %slice = arith.divui %index, %slice_pitch : index
      %plane = arith.divui %index, %plane_pitch : index
      %channel = arith.remui %plane, %channels : index
      %center = memref.load %mean[%slice] : memref<896xf32>
      %scale = memref.load %denom[%slice] : memref<896xf32>
      %gain = memref.load %w[%channel] : memref<64xf32>
      %offset = memref.load %b[%channel] : memref<64xf32>
      %v = memref.load %x[%index] : memref<1879048192xf32>
      %difference = arith.subf %v, %center : f32
      %normalized = arith.divf %difference, %scale : f32
      %scaled = arith.mulf %normalized, %gain : f32
      %shifted = arith.addf %scaled, %offset : f32
      memref.store %shifted, %y[%index] : memref<1879048192xf32>
    } {kcert.id = "elem"}
    return
  }
}
