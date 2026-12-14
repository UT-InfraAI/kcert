module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%qweight: memref<256xi32>, %qzeros: memref<2xi32>, %scales: memref<16xf32>, %output: memref<2048xf32>, %rows: index) {
    func.call @awq_dequantize(%qweight, %qzeros, %scales, %output, %rows) {kcert.stage = "awq_dequantize"} : (memref<256xi32>, memref<2xi32>, memref<16xf32>, memref<2048xf32>, index) -> ()
    return
  }

  func.func @awq_dequantize(%qweight: memref<256xi32>, %qzeros: memref<2xi32>, %scales: memref<16xf32>, %output: memref<2048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %eight = arith.constant 8 : index
    %group_size = arith.constant 128 : index
    %mask = arith.constant 15 : i32
    %lane0 = arith.constant 0 : index
    %shift0 = arith.constant 0 : i32
    %lane1 = arith.constant 1 : index
    %shift1 = arith.constant 16 : i32
    %lane2 = arith.constant 2 : index
    %shift2 = arith.constant 4 : i32
    %lane3 = arith.constant 3 : index
    %shift3 = arith.constant 20 : i32
    %lane4 = arith.constant 4 : index
    %shift4 = arith.constant 8 : i32
    %lane5 = arith.constant 5 : index
    %shift5 = arith.constant 24 : i32
    %lane6 = arith.constant 6 : index
    %shift6 = arith.constant 12 : i32
    %lane7 = arith.constant 7 : index
    %shift7 = arith.constant 28 : i32
    scf.for %row = %zero to %rows step %one {
      %group = arith.divui %row, %group_size : index
      %scale_base = arith.muli %group, %eight : index
      %output_base = arith.muli %row, %eight : index
      %packed_weight = memref.load %qweight[%row] : memref<256xi32>
      %packed_zero = memref.load %qzeros[%group] : memref<2xi32>
      %w_shift0 = arith.shrui %packed_weight, %shift0 : i32
      %z_shift0 = arith.shrui %packed_zero, %shift0 : i32
      %w0 = arith.andi %w_shift0, %mask : i32
      %z0 = arith.andi %z_shift0, %mask : i32
      %difference0 = arith.subi %w0, %z0 : i32
      %converted0 = arith.sitofp %difference0 : i32 to f32
      %scale_index0 = arith.addi %scale_base, %lane0 : index
      %scale0 = memref.load %scales[%scale_index0] : memref<16xf32>
      %result0 = arith.mulf %converted0, %scale0 : f32
      %output_index0 = arith.addi %output_base, %lane0 : index
      memref.store %result0, %output[%output_index0] : memref<2048xf32>
      %w_shift1 = arith.shrui %packed_weight, %shift1 : i32
      %z_shift1 = arith.shrui %packed_zero, %shift1 : i32
      %w1 = arith.andi %w_shift1, %mask : i32
      %z1 = arith.andi %z_shift1, %mask : i32
      %difference1 = arith.subi %w1, %z1 : i32
      %converted1 = arith.sitofp %difference1 : i32 to f32
      %scale_index1 = arith.addi %scale_base, %lane1 : index
      %scale1 = memref.load %scales[%scale_index1] : memref<16xf32>
      %result1 = arith.mulf %converted1, %scale1 : f32
      %output_index1 = arith.addi %output_base, %lane1 : index
      memref.store %result1, %output[%output_index1] : memref<2048xf32>
      %w_shift2 = arith.shrui %packed_weight, %shift2 : i32
      %z_shift2 = arith.shrui %packed_zero, %shift2 : i32
      %w2 = arith.andi %w_shift2, %mask : i32
      %z2 = arith.andi %z_shift2, %mask : i32
      %difference2 = arith.subi %w2, %z2 : i32
      %converted2 = arith.sitofp %difference2 : i32 to f32
      %scale_index2 = arith.addi %scale_base, %lane2 : index
      %scale2 = memref.load %scales[%scale_index2] : memref<16xf32>
      %result2 = arith.mulf %converted2, %scale2 : f32
      %output_index2 = arith.addi %output_base, %lane2 : index
      memref.store %result2, %output[%output_index2] : memref<2048xf32>
      %w_shift3 = arith.shrui %packed_weight, %shift3 : i32
      %z_shift3 = arith.shrui %packed_zero, %shift3 : i32
      %w3 = arith.andi %w_shift3, %mask : i32
      %z3 = arith.andi %z_shift3, %mask : i32
      %difference3 = arith.subi %w3, %z3 : i32
      %converted3 = arith.sitofp %difference3 : i32 to f32
      %scale_index3 = arith.addi %scale_base, %lane3 : index
      %scale3 = memref.load %scales[%scale_index3] : memref<16xf32>
      %result3 = arith.mulf %converted3, %scale3 : f32
      %output_index3 = arith.addi %output_base, %lane3 : index
      memref.store %result3, %output[%output_index3] : memref<2048xf32>
      %w_shift4 = arith.shrui %packed_weight, %shift4 : i32
      %z_shift4 = arith.shrui %packed_zero, %shift4 : i32
      %w4 = arith.andi %w_shift4, %mask : i32
      %z4 = arith.andi %z_shift4, %mask : i32
      %difference4 = arith.subi %w4, %z4 : i32
      %converted4 = arith.sitofp %difference4 : i32 to f32
      %scale_index4 = arith.addi %scale_base, %lane4 : index
      %scale4 = memref.load %scales[%scale_index4] : memref<16xf32>
      %result4 = arith.mulf %converted4, %scale4 : f32
      %output_index4 = arith.addi %output_base, %lane4 : index
      memref.store %result4, %output[%output_index4] : memref<2048xf32>
      %w_shift5 = arith.shrui %packed_weight, %shift5 : i32
      %z_shift5 = arith.shrui %packed_zero, %shift5 : i32
      %w5 = arith.andi %w_shift5, %mask : i32
      %z5 = arith.andi %z_shift5, %mask : i32
      %difference5 = arith.subi %w5, %z5 : i32
      %converted5 = arith.sitofp %difference5 : i32 to f32
      %scale_index5 = arith.addi %scale_base, %lane5 : index
      %scale5 = memref.load %scales[%scale_index5] : memref<16xf32>
      %result5 = arith.mulf %converted5, %scale5 : f32
      %output_index5 = arith.addi %output_base, %lane5 : index
      memref.store %result5, %output[%output_index5] : memref<2048xf32>
      %w_shift6 = arith.shrui %packed_weight, %shift6 : i32
      %z_shift6 = arith.shrui %packed_zero, %shift6 : i32
      %w6 = arith.andi %w_shift6, %mask : i32
      %z6 = arith.andi %z_shift6, %mask : i32
      %difference6 = arith.subi %w6, %z6 : i32
      %converted6 = arith.sitofp %difference6 : i32 to f32
      %scale_index6 = arith.addi %scale_base, %lane6 : index
      %scale6 = memref.load %scales[%scale_index6] : memref<16xf32>
      %result6 = arith.mulf %converted6, %scale6 : f32
      %output_index6 = arith.addi %output_base, %lane6 : index
      memref.store %result6, %output[%output_index6] : memref<2048xf32>
      %w_shift7 = arith.shrui %packed_weight, %shift7 : i32
      %z_shift7 = arith.shrui %packed_zero, %shift7 : i32
      %w7 = arith.andi %w_shift7, %mask : i32
      %z7 = arith.andi %z_shift7, %mask : i32
      %difference7 = arith.subi %w7, %z7 : i32
      %converted7 = arith.sitofp %difference7 : i32 to f32
      %scale_index7 = arith.addi %scale_base, %lane7 : index
      %scale7 = memref.load %scales[%scale_index7] : memref<16xf32>
      %result7 = arith.mulf %converted7, %scale7 : f32
      %output_index7 = arith.addi %output_base, %lane7 : index
      memref.store %result7, %output[%output_index7] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }
}
