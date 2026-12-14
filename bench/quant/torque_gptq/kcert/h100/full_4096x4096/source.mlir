module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%weights: memref<2097152xi32>, %scales: memref<4096xf16>, %zeros: memref<4096xf16>, %activation: memref<4096xf16>, %output: memref<4096xf32>) {
    %c32 = arith.constant 32 : index
    %c1 = arith.constant 1 : index
    %partial = memref.alloc() : memref<131072xf32>
    func.call @gptq_pass1(%weights, %scales, %zeros, %activation, %partial, %c32) {kcert.stage = "pass1"} : (memref<2097152xi32>, memref<4096xf16>, memref<4096xf16>, memref<4096xf16>, memref<131072xf32>, index) -> ()
    func.call @gptq_reduce(%partial, %output, %c1) {kcert.stage = "reduce"} : (memref<131072xf32>, memref<4096xf32>, index) -> ()
    return
  }

  func.func @gptq_pass1(%weights: memref<2097152xi32>, %scales: memref<4096xf16>, %zeros: memref<4096xf16>, %activation: memref<4096xf16>, %partial: memref<131072xf32>, %count: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 4096 : index
    %tiles = arith.constant 32 : index
    %eight = arith.constant 8 : index
    %sixteen = arith.constant 16 : index
    %initial = arith.constant 0.0 : f32
    %negative_one = arith.constant -1.0 : f32
    %mask = arith.constant 15 : i32
    %shift0 = arith.constant 0 : i32
    %offset0 = arith.constant 0 : index
    %shift1 = arith.constant 4 : i32
    %offset1 = arith.constant 1 : index
    %shift2 = arith.constant 8 : i32
    %offset2 = arith.constant 2 : index
    %shift3 = arith.constant 12 : i32
    %offset3 = arith.constant 3 : index
    %shift4 = arith.constant 16 : i32
    %offset4 = arith.constant 4 : index
    %shift5 = arith.constant 20 : i32
    %offset5 = arith.constant 5 : index
    %shift6 = arith.constant 24 : i32
    %offset6 = arith.constant 6 : index
    %shift7 = arith.constant 28 : i32
    %offset7 = arith.constant 7 : index
    scf.for %tile = %zero to %count step %one {
      %output_base = arith.muli %tile, %columns : index
      %row_base = arith.muli %tile, %sixteen : index
      scf.for %column = %zero to %columns step %one {
        %scales16 = memref.load %scales[%column] : memref<4096xf16>
        %scales32 = arith.extf %scales16 : f16 to f32
        %zeros16 = memref.load %zeros[%column] : memref<4096xf16>
        %zeros32 = arith.extf %zeros16 : f16 to f32
        %negative_zero = arith.mulf %zeros32, %negative_one : f32
        %sum = scf.for %row = %zero to %sixteen step %one iter_args(%acc = %initial) -> (f32) {
          %packed_row = arith.addi %row_base, %row : index
          %weight_base = arith.muli %packed_row, %columns : index
          %weight_index = arith.addi %weight_base, %column : index
          %word = memref.load %weights[%weight_index] : memref<2097152xi32>
          %k_base = arith.muli %packed_row, %eight : index
          %shifted0 = arith.shrui %word, %shift0 : i32
          %nibble0 = arith.andi %shifted0, %mask : i32
          %shifted1 = arith.shrui %word, %shift1 : i32
          %nibble1 = arith.andi %shifted1, %mask : i32
          %shifted2 = arith.shrui %word, %shift2 : i32
          %nibble2 = arith.andi %shifted2, %mask : i32
          %shifted3 = arith.shrui %word, %shift3 : i32
          %nibble3 = arith.andi %shifted3, %mask : i32
          %shifted4 = arith.shrui %word, %shift4 : i32
          %nibble4 = arith.andi %shifted4, %mask : i32
          %shifted5 = arith.shrui %word, %shift5 : i32
          %nibble5 = arith.andi %shifted5, %mask : i32
          %shifted6 = arith.shrui %word, %shift6 : i32
          %nibble6 = arith.andi %shifted6, %mask : i32
          %shifted7 = arith.shrui %word, %shift7 : i32
          %nibble7 = arith.andi %shifted7, %mask : i32
          %q0 = arith.sitofp %nibble0 : i32 to f32
          %q4 = arith.sitofp %nibble4 : i32 to f32
          %q1 = arith.sitofp %nibble1 : i32 to f32
          %q5 = arith.sitofp %nibble5 : i32 to f32
          %q2 = arith.sitofp %nibble2 : i32 to f32
          %q6 = arith.sitofp %nibble6 : i32 to f32
          %q3 = arith.sitofp %nibble3 : i32 to f32
          %q7 = arith.sitofp %nibble7 : i32 to f32
          %scaled0 = arith.mulf %scales32, %q0 : f32
          %dequant0 = arith.addf %scaled0, %negative_zero : f32
          %k0 = arith.addi %k_base, %offset0 : index
          %x16_0 = memref.load %activation[%k0] : memref<4096xf16>
          %x0 = arith.extf %x16_0 : f16 to f32
          %acc0 = math.fma %dequant0, %x0, %acc : f32
          %scaled1 = arith.mulf %scales32, %q1 : f32
          %dequant1 = arith.addf %scaled1, %negative_zero : f32
          %k1 = arith.addi %k_base, %offset1 : index
          %x16_1 = memref.load %activation[%k1] : memref<4096xf16>
          %x1 = arith.extf %x16_1 : f16 to f32
          %acc1 = math.fma %dequant1, %x1, %acc0 : f32
          %scaled2 = arith.mulf %scales32, %q2 : f32
          %dequant2 = arith.addf %scaled2, %negative_zero : f32
          %k2 = arith.addi %k_base, %offset2 : index
          %x16_2 = memref.load %activation[%k2] : memref<4096xf16>
          %x2 = arith.extf %x16_2 : f16 to f32
          %acc2 = math.fma %dequant2, %x2, %acc1 : f32
          %scaled3 = arith.mulf %scales32, %q3 : f32
          %dequant3 = arith.addf %scaled3, %negative_zero : f32
          %k3 = arith.addi %k_base, %offset3 : index
          %x16_3 = memref.load %activation[%k3] : memref<4096xf16>
          %x3 = arith.extf %x16_3 : f16 to f32
          %acc3 = math.fma %dequant3, %x3, %acc2 : f32
          %scaled4 = arith.mulf %scales32, %q4 : f32
          %dequant4 = arith.addf %scaled4, %negative_zero : f32
          %k4 = arith.addi %k_base, %offset4 : index
          %x16_4 = memref.load %activation[%k4] : memref<4096xf16>
          %x4 = arith.extf %x16_4 : f16 to f32
          %acc4 = math.fma %dequant4, %x4, %acc3 : f32
          %scaled5 = arith.mulf %scales32, %q5 : f32
          %dequant5 = arith.addf %scaled5, %negative_zero : f32
          %k5 = arith.addi %k_base, %offset5 : index
          %x16_5 = memref.load %activation[%k5] : memref<4096xf16>
          %x5 = arith.extf %x16_5 : f16 to f32
          %acc5 = math.fma %dequant5, %x5, %acc4 : f32
          %scaled6 = arith.mulf %scales32, %q6 : f32
          %dequant6 = arith.addf %scaled6, %negative_zero : f32
          %k6 = arith.addi %k_base, %offset6 : index
          %x16_6 = memref.load %activation[%k6] : memref<4096xf16>
          %x6 = arith.extf %x16_6 : f16 to f32
          %acc6 = math.fma %dequant6, %x6, %acc5 : f32
          %scaled7 = arith.mulf %scales32, %q7 : f32
          %dequant7 = arith.addf %scaled7, %negative_zero : f32
          %k7 = arith.addi %k_base, %offset7 : index
          %x16_7 = memref.load %activation[%k7] : memref<4096xf16>
          %x7 = arith.extf %x16_7 : f16 to f32
          %acc7 = math.fma %dequant7, %x7, %acc6 : f32
          scf.yield %acc7 : f32
        } {kcert.id = "k"}
        %output_index = arith.addi %output_base, %column : index
        memref.store %sum, %partial[%output_index] : memref<131072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gptq_reduce(%partial: memref<131072xf32>, %output: memref<4096xf32>, %count: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 4096 : index
    %tiles = arith.constant 32 : index
    %initial = arith.constant 0.0 : f32
    scf.for %batch = %zero to %count step %one {
      %output_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %sum = scf.for %tile = %zero to %tiles step %one iter_args(%acc = %initial) -> (f32) {
          %base = arith.muli %tile, %columns : index
          %index = arith.addi %base, %column : index
          %value = memref.load %partial[%index] : memref<131072xf32>
          %next = arith.addf %acc, %value : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %output_index = arith.addi %output_base, %column : index
        memref.store %sum, %output[%output_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
