module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<256xf32>, %output: memref<256xf32>, %height: index, %width: index) {
    func.call @transpose_f32(%input, %output, %height, %width) {kcert.stage = "transpose_f32"} : (memref<256xf32>, memref<256xf32>, index, index) -> ()
    return
  }

  func.func @transpose_f32(%input: memref<256xf32>, %output: memref<256xf32>, %height: index, %width: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %row = %zero to %height step %one {
      %input_row = arith.muli %row, %width : index
      scf.for %column = %zero to %width step %one {
        %input_index = arith.addi %input_row, %column : index
        %output_column = arith.muli %column, %height : index
        %output_index = arith.addi %output_column, %row : index
        %value = memref.load %input[%input_index] : memref<256xf32>
        memref.store %value, %output[%output_index] : memref<256xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
