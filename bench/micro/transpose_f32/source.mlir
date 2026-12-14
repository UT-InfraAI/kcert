module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @transpose_f32(%input: memref<256xf32>, %output: memref<256xf32>, %height: index, %width: index) kernel {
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
        }
      }
      gpu.return
    }
  }
}
