module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1879048192xf32>, %y: memref<1879048192xf32>, %planes: index, %count: index) {
    %s1 = memref.alloc() : memref<7340032xf32>
    %s2 = memref.alloc() : memref<7340032xf32>
    %t1 = memref.alloc() : memref<229376xf32>
    %t2 = memref.alloc() : memref<229376xf32>
    %mean = memref.alloc() : memref<7168xf32>
    %denom = memref.alloc() : memref<7168xf32>
    func.call @instance_moments(%x, %s1, %s2, %planes) {kcert.stage = "moments"} : (memref<1879048192xf32>, memref<7340032xf32>, memref<7340032xf32>, index) -> ()
    func.call @instance_combine(%s1, %s2, %t1, %t2, %planes) {kcert.stage = "combine"} : (memref<7340032xf32>, memref<7340032xf32>, memref<229376xf32>, memref<229376xf32>, index) -> ()
    func.call @instance_stats(%x, %t1, %t2, %mean, %denom, %planes) {kcert.stage = "stats"} : (memref<1879048192xf32>, memref<229376xf32>, memref<229376xf32>, memref<7168xf32>, memref<7168xf32>, index) -> ()
    func.call @instance_normalize(%x, %mean, %denom, %y, %count) {kcert.stage = "normalize"} : (memref<1879048192xf32>, memref<7168xf32>, memref<7168xf32>, memref<1879048192xf32>, index) -> ()
    return
  }

  func.func @instance_moments(%x: memref<1879048192xf32>, %s1: memref<7340032xf32>, %s2: memref<7340032xf32>, %planes: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 64 : index
    %columns = arith.constant 4096 : index
    %packets = arith.constant 1024 : index
    %lanes = arith.constant 4 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %plane_pitch = arith.constant 262144 : index
    %initial = arith.constant 0.0 : f32
    %negative_unit = arith.constant -1.0 : f32
    scf.for %plane = %zero to %planes step %one {
      %base = arith.muli %plane, %plane_pitch : index
      %out_base = arith.muli %plane, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %shift = memref.load %x[%base] : memref<1879048192xf32>
        %negated = arith.mulf %shift, %negative_unit : f32
        %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index0 = arith.addi %row_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %v0 = memref.load %x[%index0] : memref<1879048192xf32>
          %d0 = arith.addf %v0, %negated : f32
          %a0 = arith.addf %a, %d0 : f32
          %q0 = arith.mulf %d0, %d0 : f32
          %b0 = arith.addf %b, %q0 : f32
          %v1 = memref.load %x[%index1] : memref<1879048192xf32>
          %d1 = arith.addf %v1, %negated : f32
          %a1 = arith.addf %a0, %d1 : f32
          %q1 = arith.mulf %d1, %d1 : f32
          %b1 = arith.addf %b0, %q1 : f32
          %v2 = memref.load %x[%index2] : memref<1879048192xf32>
          %d2 = arith.addf %v2, %negated : f32
          %a2 = arith.addf %a1, %d2 : f32
          %q2 = arith.mulf %d2, %d2 : f32
          %b2 = arith.addf %b1, %q2 : f32
          %v3 = memref.load %x[%index3] : memref<1879048192xf32>
          %d3 = arith.addf %v3, %negated : f32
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

  func.func @instance_combine(%s1: memref<7340032xf32>, %s2: memref<7340032xf32>, %t1: memref<229376xf32>, %t2: memref<229376xf32>, %planes: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 32 : index
    %columns = arith.constant 32 : index
    %plane_pitch = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %plane = %zero to %planes step %one {
      %base = arith.muli %plane, %plane_pitch : index
      %out_base = arith.muli %plane, %columns : index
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

  func.func @instance_stats(%x: memref<1879048192xf32>, %t1: memref<229376xf32>, %t2: memref<229376xf32>, %mean: memref<7168xf32>, %denom: memref<7168xf32>, %planes: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 32 : index
    %plane_pitch = arith.constant 262144 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 262144.0 : f32
    %negative_unit = arith.constant -1.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %plane = %zero to %planes step %one {
      %base = arith.muli %plane, %columns : index
      %first = arith.muli %plane, %plane_pitch : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %x[%first] : memref<1879048192xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<229376xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<229376xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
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
        memref.store %average, %mean[%out_index] : memref<7168xf32>
        memref.store %root, %denom[%out_index] : memref<7168xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @instance_normalize(%x: memref<1879048192xf32>, %mean: memref<7168xf32>, %denom: memref<7168xf32>, %y: memref<1879048192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane_pitch = arith.constant 262144 : index
    %negative_unit = arith.constant -1.0 : f32
    scf.for %index = %zero to %count step %one {
      %plane = arith.divui %index, %plane_pitch : index
      %center = memref.load %mean[%plane] : memref<7168xf32>
      %scale = memref.load %denom[%plane] : memref<7168xf32>
      %v = memref.load %x[%index] : memref<1879048192xf32>
      %negated = arith.mulf %center, %negative_unit : f32
      %difference = arith.addf %v, %negated : f32
      %normalized = arith.divf %difference, %scale : f32
      memref.store %normalized, %y[%index] : memref<1879048192xf32>
    } {kcert.id = "elem"}
    return
  }
}
