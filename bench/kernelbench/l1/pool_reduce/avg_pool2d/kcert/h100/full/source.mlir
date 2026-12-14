module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<4294967296xf32>, %output: memref<35426304xf32>, %channels: index) {
    func.call @avg_pool2d(%input, %output, %channels) {kcert.stage = "avg_pool2d"} : (memref<4294967296xf32>, memref<35426304xf32>, index) -> ()
    return
  }

  func.func @avg_pool2d(%input: memref<4294967296xf32>, %output: memref<35426304xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 2048 : index
    %width = arith.constant 2048 : index
    %plane = arith.constant 4194304 : index
    %outputs = arith.constant 34596 : index
    %output_width = arith.constant 186 : index
    %window_width = arith.constant 11 : index
    %window_count = arith.constant 121 : index
    %stride_h = arith.constant 11 : index
    %stride_w = arith.constant 11 : index
    %zero_float = arith.constant 0.0 : f32
    %divisor = arith.constant 121.0 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %plane : index
      %out_base = arith.muli %channel, %outputs : index
      scf.for %position = %zero to %outputs step %one {
        %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {
          %out_h = arith.divui %position, %output_width : index
          %out_w = arith.remui %position, %output_width : index
          %lane_h = arith.divui %lane, %window_width : index
          %lane_w = arith.remui %lane, %window_width : index
          %start_h = arith.muli %out_h, %stride_h : index
          %start_w = arith.muli %out_w, %stride_w : index
          %row = arith.addi %start_h, %lane_h : index
          %column = arith.addi %start_w, %lane_w : index
          %row_base = arith.muli %row, %width : index
          %local = arith.addi %row_base, %column : index
          %address = arith.addi %base, %local : index
          %loaded = memref.load %input[%address] : memref<4294967296xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<35426304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
