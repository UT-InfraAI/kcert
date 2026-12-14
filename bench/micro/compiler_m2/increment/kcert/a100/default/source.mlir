module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<4xi32>, %output: memref<4xi32>, %n: index) {
    func.call @increment(%input, %output, %n) {kcert.stage = "increment"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    return
  }

  func.func @increment(%input: memref<4xi32>, %output: memref<4xi32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %one = arith.constant 1 : i32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<4xi32>
      %y = arith.addi %x, %one : i32
      memref.store %y, %output[%i] : memref<4xi32>
    } {kcert.id = "elem"}
    return
  }
}
