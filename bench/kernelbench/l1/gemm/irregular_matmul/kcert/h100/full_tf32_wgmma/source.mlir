module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<24196545xf32>, %ap: memref<25952256xf32>, %b: memref<17461029xf32>, %bp: memref<18874368xf32>, %c: memref<48581805xf32>) {
    %c8448 = arith.constant 8448 : index
    %c6144 = arith.constant 6144 : index
    %c3072 = arith.constant 3072 : index
    %cp = memref.alloc() : memref<51904512xf32>
    func.call @pad_a(%a, %ap) {kcert.stage = "pad_a"} : (memref<24196545xf32>, memref<25952256xf32>) -> ()
    func.call @pad_b(%b, %bp) {kcert.stage = "pad_b"} : (memref<17461029xf32>, memref<18874368xf32>) -> ()
    func.call @gemm(%ap, %bp, %cp, %c8448, %c6144, %c3072) {kcert.stage = "gemm"} : (memref<25952256xf32>, memref<18874368xf32>, memref<51904512xf32>, index, index, index) -> ()
    func.call @unpad_c(%cp, %c) {kcert.stage = "unpad_c"} : (memref<51904512xf32>, memref<48581805xf32>) -> ()
    return
  }

  func.func @pad_a(%a: memref<24196545xf32>, %ap: memref<25952256xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25952256 = arith.constant 25952256 : index
    %c8205 = arith.constant 8205 : index
    %c2949 = arith.constant 2949 : index
    %c3072 = arith.constant 3072 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %c25952256 step %one {
      %row = arith.divui %i, %c3072 : index
      %col = arith.remui %i, %c3072 : index
      %ok_r = arith.cmpi ult, %row, %c8205 : index
      %ok_c = arith.cmpi ult, %col, %c2949 : index
      %r_cl = arith.remui %row, %c8205 : index
      %c_cl = arith.remui %col, %c2949 : index
      %rb = arith.muli %r_cl, %c2949 : index
      %addr = arith.addi %rb, %c_cl : index
      %raw = memref.load %a[%addr] : memref<24196545xf32>
      %v1 = arith.select %ok_r, %raw, %f00000000 : f32
      %val = arith.select %ok_c, %v1, %f00000000 : f32
      memref.store %val, %ap[%i] : memref<25952256xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pad_b(%b: memref<17461029xf32>, %bp: memref<18874368xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c18874368 = arith.constant 18874368 : index
    %c2949 = arith.constant 2949 : index
    %c5921 = arith.constant 5921 : index
    %c6144 = arith.constant 6144 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %c18874368 step %one {
      %row = arith.divui %i, %c6144 : index
      %col = arith.remui %i, %c6144 : index
      %ok_r = arith.cmpi ult, %row, %c2949 : index
      %ok_c = arith.cmpi ult, %col, %c5921 : index
      %r_cl = arith.remui %row, %c2949 : index
      %c_cl = arith.remui %col, %c5921 : index
      %rb = arith.muli %r_cl, %c5921 : index
      %addr = arith.addi %rb, %c_cl : index
      %raw = memref.load %b[%addr] : memref<17461029xf32>
      %v1 = arith.select %ok_r, %raw, %f00000000 : f32
      %val = arith.select %ok_c, %v1, %f00000000 : f32
      memref.store %val, %bp[%i] : memref<18874368xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @gemm(%a: memref<25952256xf32>, %b: memref<18874368xf32>, %c: memref<51904512xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3072 : index
    %n = arith.constant 6144 : index
    %initial = arith.constant 0.0 : f32
    %lit3f800000 = arith.constant 0x3F800000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<25952256xf32>
          %bv = memref.load %b[%b_index] : memref<18874368xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_out = arith.mulf %dot, %lit3f800000 : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_out, %c[%c_index] : memref<51904512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @unpad_c(%cp: memref<51904512xf32>, %c: memref<48581805xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c48581805 = arith.constant 48581805 : index
    %c5921 = arith.constant 5921 : index
    %c6144 = arith.constant 6144 : index
    scf.for %i = %zero to %c48581805 step %one {
      %row = arith.divui %i, %c5921 : index
      %col = arith.remui %i, %c5921 : index
      %rb = arith.muli %row, %c6144 : index
      %addr = arith.addi %rb, %col : index
      %v = memref.load %cp[%addr] : memref<51904512xf32>
      memref.store %v, %c[%i] : memref<48581805xf32>
    } {kcert.id = "elem"}
    return
  }
}
