module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<4xf32>, %b: memref<16xf32>, %c: memref<16xf32>, %rows: index) {
    func.call @diagonal_matmul(%a, %b, %c, %rows) {kcert.stage = "diagonal_matmul"} : (memref<4xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    return
  }

  func.func @diagonal_matmul(%a: memref<4xf32>, %b: memref<16xf32>, %c: memref<16xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %width = arith.constant 4 : index
    scf.for %i = %zero to %rows step %one {
      %row_value = memref.load %a[%i] : memref<4xf32>
      %row = arith.muli %i, %width : index
      scf.for %j = %zero to %width step %one {
        %k = arith.addi %row, %j : index
        %x = memref.load %b[%k] : memref<16xf32>
        %y = arith.mulf %row_value, %x : f32
        memref.store %y, %c[%k] : memref<16xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
