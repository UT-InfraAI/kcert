module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%conv: memref<528515072xf32>, %b0: memref<128xf32>, %output: memref<4129024xf32>, %rows: index) {
    func.call @channel_min(%conv, %b0, %output, %rows) {kcert.stage = "channel_min"} : (memref<528515072xf32>, memref<128xf32>, memref<4129024xf32>, index) -> ()
    return
  }

  func.func @channel_min(%conv: memref<528515072xf32>, %b0: memref<128xf32>, %output: memref<4129024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64516 : index
    %count = arith.constant 128 : index
    %pitch = arith.constant 64516 : index
    %row_stride = arith.constant 8258048 : index
    %scale = arith.constant 0x40000000 : f32
    %initial = arith.constant 0x7F800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %conv[%index] : memref<528515072xf32>
          %bias = memref.load %b0[%k] : memref<128xf32>
          %biased = arith.addf %x, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %acc, %scaled : f32
          %picked = arith.select %keep_acc, %acc, %scaled : f32
          %next = arith.select %acc_ordered, %picked, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<4129024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
