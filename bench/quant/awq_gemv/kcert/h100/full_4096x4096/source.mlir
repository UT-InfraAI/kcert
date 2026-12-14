module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%qweight: memref<2097152xi32>, %qzeros: memref<16384xi32>, %scales: memref<131072xf16>, %activations: memref<4096xf16>, %output: memref<4096xf16>, %rows: index, %vectors: index) {
    func.call @awq_gemv(%qweight, %qzeros, %scales, %activations, %output, %rows, %vectors) {kcert.stage = "awq_gemv"} : (memref<2097152xi32>, memref<16384xi32>, memref<131072xf16>, memref<4096xf16>, memref<4096xf16>, index, index) -> ()
    return
  }

  func.func @awq_gemv(%qweight: memref<2097152xi32>, %qzeros: memref<16384xi32>, %scales: memref<131072xf16>, %activations: memref<4096xf16>, %output: memref<4096xf16>, %rows: index, %vectors: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %four = arith.constant 4 : index
    %eight = arith.constant 8 : index
    %sixteen = arith.constant 16 : index
    %columns = arith.constant 4096 : index
    %matrix_columns = arith.constant 4096 : index
    %packed_columns = arith.constant 512 : index
    %group_size = arith.constant 128 : index
    %rows_capacity = arith.constant 4096 : index
    %mask = arith.constant 15 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %batch = %zero to %vectors step %one {
      %activation_base = arith.muli %batch, %rows_capacity : index
      %output_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %packed_column = arith.divui %column, %eight : index
        %lane = arith.remui %column, %eight : index
        %parity = arith.remui %lane, %two : index
        %half_lane = arith.divui %lane, %two : index
        %high_shift = arith.muli %parity, %sixteen : index
        %low_shift = arith.muli %half_lane, %four : index
        %shift_index = arith.addi %high_shift, %low_shift : index
        %shift = arith.index_castui %shift_index : index to i32
        %sum = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %group = arith.divui %row, %group_size : index
          %weight_base = arith.muli %row, %packed_columns : index
          %weight_index = arith.addi %weight_base, %packed_column : index
          %zero_base = arith.muli %group, %packed_columns : index
          %zero_index = arith.addi %zero_base, %packed_column : index
          %scale_base = arith.muli %group, %matrix_columns : index
          %scale_index = arith.addi %scale_base, %column : index
          %activation_index = arith.addi %activation_base, %row : index
          %packed_weight = memref.load %qweight[%weight_index] : memref<2097152xi32>
          %packed_zero = memref.load %qzeros[%zero_index] : memref<16384xi32>
          %shifted_weight = arith.shrui %packed_weight, %shift : i32
          %shifted_zero = arith.shrui %packed_zero, %shift : i32
          %weight = arith.andi %shifted_weight, %mask : i32
          %zero_point = arith.andi %shifted_zero, %mask : i32
          %difference = arith.subi %weight, %zero_point : i32
          %converted = arith.sitofp %difference : i32 to f16
          %scale = memref.load %scales[%scale_index] : memref<131072xf16>
          %dequantized = arith.mulf %converted, %scale : f16
          %activation = memref.load %activations[%activation_index] : memref<4096xf16>
          %weight32 = arith.extf %dequantized : f16 to f32
          %activation32 = arith.extf %activation : f16 to f32
          %product = arith.mulf %activation32, %weight32 : f32
          %next = arith.addf %acc, %product : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.truncf %sum : f32 to f16
        %output_index = arith.addi %output_base, %column : index
        memref.store %result, %output[%output_index] : memref<4096xf16>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
