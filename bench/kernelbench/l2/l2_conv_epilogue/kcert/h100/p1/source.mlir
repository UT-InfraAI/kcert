module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%conv: memref<260112384xf32>, %b0: memref<128xf32>, %b1: memref<128xf32>, %output: memref<260112384xf32>, %count: index) {
    func.call @epilogue(%conv, %b0, %b1, %output, %count) {kcert.stage = "epilogue"} : (memref<260112384xf32>, memref<128xf32>, memref<128xf32>, memref<260112384xf32>, index) -> ()
    return
  }

  func.func @epilogue(%conv: memref<260112384xf32>, %b0: memref<128xf32>, %b1: memref<128xf32>, %output: memref<260112384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_plane = arith.constant 15876 : index
    %channels = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane = arith.divui %i, %out_plane : index
      %channel = arith.remui %plane, %channels : index
      %v0 = memref.load %conv[%i] : memref<260112384xf32>
      %p1 = memref.load %b0[%channel] : memref<128xf32>
      %v1 = arith.addf %v0, %p1 : f32
      %n2 = arith.cmpf ole, %v1, %fzero : f32
      %v2 = arith.select %n2, %fzero, %v1 : f32
      %p3 = memref.load %b1[%channel] : memref<128xf32>
      %v3 = arith.addf %v2, %p3 : f32
      memref.store %v3, %output[%i] : memref<260112384xf32>
    } {kcert.id = "elem"}
    return
  }
}
