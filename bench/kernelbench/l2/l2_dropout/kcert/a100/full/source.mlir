module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%out: memref<110215168xf32>, %count: index) {
    func.call @zero(%out, %count) {kcert.stage = "zero"} : (memref<110215168xf32>, index) -> ()
    return
  }

  func.func @zero(%out: memref<110215168xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      memref.store %f00000000, %out[%i] : memref<110215168xf32>
    } {kcert.id = "elem"}
    return
  }
}
