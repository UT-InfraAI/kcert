module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<268435456xf32>, %w: memref<73728xf32>, %conv_bias: memref<128xf32>, %bias: memref<128xf32>, %out: memref<16xf32>, %rows: index, %tap_rows: index, %batches: index) {
    %partial = memref.alloc() : memref<524288xf32>
    %S = memref.alloc() : memref<1024xf32>
    %wsum = memref.alloc() : memref<8192xf32>
    %v = memref.alloc() : memref<2048xf32>
    func.call @plane_partial(%x, %partial, %rows) {kcert.stage = "partial"} : (memref<268435456xf32>, memref<524288xf32>, index) -> ()
    func.call @plane_total(%partial, %S, %rows) {kcert.stage = "total"} : (memref<524288xf32>, memref<1024xf32>, index) -> ()
    func.call @tap_sum(%w, %wsum, %tap_rows) {kcert.stage = "taps"} : (memref<73728xf32>, memref<8192xf32>, index) -> ()
    func.call @plane_dot(%S, %wsum, %conv_bias, %bias, %v, %batches) {kcert.stage = "mean"} : (memref<1024xf32>, memref<8192xf32>, memref<128xf32>, memref<128xf32>, memref<2048xf32>, index) -> ()
    func.call @channel_lse(%v, %out, %batches) {kcert.stage = "lse"} : (memref<2048xf32>, memref<16xf32>, index) -> ()
    return
  }

  func.func @plane_partial(%input: memref<268435456xf32>, %output: memref<524288xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 512 : index
    %count = arith.constant 512 : index
    %pitch = arith.constant 512 : index
    %row_stride = arith.constant 262144 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<268435456xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @plane_total(%input: memref<524288xf32>, %output: memref<1024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 512 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<524288xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tap_sum(%input: memref<73728xf32>, %output: memref<8192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 9 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 9 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<73728xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @plane_dot(%a: memref<1024xf32>, %b: memref<8192xf32>, %conv_bias: memref<128xf32>, %bias: memref<128xf32>, %output: memref<2048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 128 : index
    %count = arith.constant 64 : index
    %c_divisor = arith.constant 264196.0 : f32
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %a_base = arith.muli %r, %count : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %k : index
          %b_row = arith.muli %k, %columns : index
          %b_index = arith.addi %b_row, %column : index
          %x = memref.load %a[%a_index] : memref<1024xf32>
          %y = memref.load %b[%b_index] : memref<8192xf32>
          %product = arith.mulf %x, %y : f32
          %next = arith.addf %acc, %product : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %conv_bias_value = memref.load %conv_bias[%column] : memref<128xf32>
        %bias_value = memref.load %bias[%column] : memref<128xf32>
        %post0 = arith.divf %folded, %c_divisor : f32
        %post1 = arith.addf %post0, %conv_bias_value : f32
        %post2 = arith.addf %post1, %bias_value : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %post2, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_lse(%input: memref<2048xf32>, %output: memref<16xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %plane = arith.constant 1 : index
    %row_stride = arith.constant 128 : index
    %c_ten = arith.constant 10.0 : f32
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %plane : index
      scf.for %s = %zero to %plane step %one {
        %column_base = arith.addi %base, %s : index
        %maximum = scf.for %c = %zero to %channels step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %offset_max = arith.muli %c, %plane : index
          %index_max = arith.addi %column_base, %offset_max : index
          %x_max = memref.load %input[%index_max] : memref<2048xf32>
          %greater = arith.cmpf ogt, %x_max, %running_max : f32
          %unordered = arith.cmpf uno, %x_max, %x_max : f32
          %ordered_max = arith.select %greater, %x_max, %running_max : f32
          %next_max = arith.select %unordered, %x_max, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %c = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %offset_sum = arith.muli %c, %plane : index
          %index_sum = arith.addi %column_base, %offset_sum : index
          %x_sum = memref.load %input[%index_sum] : memref<2048xf32>
          %shifted = arith.subf %x_sum, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %logarithm = math.log %sum {kcert.arithmetic = "fp32-log-approx/v1"} : f32
        %lse = arith.addf %logarithm, %maximum : f32
        %post0 = arith.mulf %lse, %c_ten : f32
        %out_index = arith.addi %out_base, %s : index
        memref.store %post0, %output[%out_index] : memref<16xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
