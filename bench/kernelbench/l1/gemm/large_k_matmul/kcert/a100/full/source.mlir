module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<134217728xf32>, %b: memref<134217728xf32>, %c: memref<65536xf32>) {
    %c131072 = arith.constant 131072 : index
    %c256 = arith.constant 256 : index
    %c1024 = arith.constant 1024 : index
    %w = memref.alloc() : memref<33554432xf32>
    func.call @split_partials(%a, %b, %w, %c131072, %c256, %c1024) {kcert.stage = "split_partials"} : (memref<134217728xf32>, memref<134217728xf32>, memref<33554432xf32>, index, index, index) -> ()
    func.call @split_reduce(%w, %c, %c256) {kcert.stage = "split_reduce"} : (memref<33554432xf32>, memref<65536xf32>, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<134217728xf32>, %b: memref<134217728xf32>, %c: memref<33554432xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 524288 : index
    %n = arith.constant 256 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 262144 : index
    %sa = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %arp = arith.muli %ar, %k : index
      %a_base = arith.addi %abat, %arp : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<134217728xf32>
          %bv = memref.load %b[%b_index] : memref<134217728xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<33554432xf32>, %out: memref<65536xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 512 : index
    %n = arith.constant 256 : index
    %slice_pitch = arith.constant 65536 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<33554432xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %base, %column : index
        memref.store %total, %out[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
