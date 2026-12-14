module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<2097152xf32>, %weight: memref<268435456xf32>, %bias: memref<16384xf32>, %state: memref<4xf32>, %out: memref<2097152xf32>, %gemm_rows: index, %gemm_k: index, %partial_rows: index, %rowmax_partial_outer: index, %rowmax_final_outer: index, %rowsum_partial_outer: index, %rowsum_final_outer: index) {
    %c16384 = arith.constant 16384 : index
    %scaled_gemm_rows_16384 = arith.muli %gemm_rows, %c16384 : index
    %partials = memref.alloc() : memref<8388608xf32>
    %gemm = memref.alloc() : memref<2097152xf32>
    %dropped = memref.alloc() : memref<2097152xf32>
    %rowmax_p = memref.alloc() : memref<32768xf32>
    %rowmax = memref.alloc() : memref<128xf32>
    %rowsum_p = memref.alloc() : memref<32768xf32>
    %rowsum = memref.alloc() : memref<128xf32>
    func.call @split_partials(%x, %weight, %partials, %partial_rows, %c16384, %gemm_k) {kcert.stage = "partials"} : (memref<2097152xf32>, memref<268435456xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%partials, %gemm, %gemm_rows) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<2097152xf32>, index) -> ()
    func.call @dropout(%gemm, %state, %bias, %dropped, %scaled_gemm_rows_16384) {kcert.stage = "dropout"} : (memref<2097152xf32>, memref<4xf32>, memref<16384xf32>, memref<2097152xf32>, index) -> ()
    func.call @rowmax_partial(%dropped, %rowmax_p, %rowmax_partial_outer) {kcert.stage = "rowmax_partial"} : (memref<2097152xf32>, memref<32768xf32>, index) -> ()
    func.call @rowmax_final(%rowmax_p, %rowmax, %rowmax_final_outer) {kcert.stage = "rowmax_final"} : (memref<32768xf32>, memref<128xf32>, index) -> ()
    func.call @rowsum_partial(%dropped, %rowmax, %rowsum_p, %rowsum_partial_outer) {kcert.stage = "rowsum_partial"} : (memref<2097152xf32>, memref<128xf32>, memref<32768xf32>, index) -> ()
    func.call @rowsum_final(%rowsum_p, %rowsum, %rowsum_final_outer) {kcert.stage = "rowsum_final"} : (memref<32768xf32>, memref<128xf32>, index) -> ()
    func.call @normalize(%dropped, %rowmax, %rowsum, %out, %scaled_gemm_rows_16384) {kcert.stage = "normalize"} : (memref<2097152xf32>, memref<128xf32>, memref<128xf32>, memref<2097152xf32>, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<2097152xf32>, %b: memref<268435456xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 16384 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 4096 : index
    %bpitch = arith.constant 16384 : index
    %sa = arith.constant 4096 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %arp = arith.muli %ar, %k : index
      %a_base = arith.addi %abat, %arp : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %bpitch : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<268435456xf32>
          %ahb = arith.bitcast %av : f32 to i32
          %ahm = arith.andi %ahb, %magnitude : i32
          %ahn = arith.cmpi ugt, %ahm, %infinity : i32
          %aha = arith.addi %ahb, %half : i32
          %ahk = arith.andi %aha, %keep : i32
          %ahs = arith.select %ahn, %canonical, %ahk : i32
          %ah = arith.bitcast %ahs : i32 to f32
          %ad = arith.subf %av, %ah : f32
          %alb = arith.bitcast %ad : f32 to i32
          %alm = arith.andi %alb, %magnitude : i32
          %aln = arith.cmpi ugt, %alm, %infinity : i32
          %ala = arith.addi %alb, %half : i32
          %alk = arith.andi %ala, %keep : i32
          %als = arith.select %aln, %canonical, %alk : i32
          %al = arith.bitcast %als : i32 to f32
          %bhb = arith.bitcast %bv : f32 to i32
          %bhm = arith.andi %bhb, %magnitude : i32
          %bhn = arith.cmpi ugt, %bhm, %infinity : i32
          %bha = arith.addi %bhb, %half : i32
          %bhk = arith.andi %bha, %keep : i32
          %bhs = arith.select %bhn, %canonical, %bhk : i32
          %bh = arith.bitcast %bhs : i32 to f32
          %bd = arith.subf %bv, %bh : f32
          %blb = arith.bitcast %bd : f32 to i32
          %blm = arith.andi %blb, %magnitude : i32
          %bln = arith.cmpi ugt, %blm, %infinity : i32
          %bla = arith.addi %blb, %half : i32
          %blk = arith.andi %bla, %keep : i32
          %bls = arith.select %bln, %canonical, %blk : i32
          %bl = arith.bitcast %bls : i32 to f32
          %t1 = math.fma %al, %bh, %carry : f32
          %t2 = math.fma %ah, %bl, %t1 : f32
          %next = math.fma %ah, %bh, %t2 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<8388608xf32>, %out: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 16384 : index
    %slice_pitch = arith.constant 2097152 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<8388608xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %base, %column : index
        memref.store %total, %out[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @dropout(%logits: memref<2097152xf32>, %state: memref<4xf32>, %bias: memref<16384xf32>, %out: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c221184 = arith.constant 221184 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c16384 = arith.constant 16384 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f3fa00000 = arith.constant 0x3FA00000 : f32
    scf.for %i = %zero to %count step %one {
      %word_32_0 = arith.constant 0 : i32
      %word_64_32 = arith.constant 32 : i64
      %word_64_2 = arith.constant 2 : i64
      %word_64_3528531795 = arith.constant 3528531795 : i64
      %word_64_3449720151 = arith.constant 3449720151 : i64
      %word_32_2654435769 = arith.constant -1640531527 : i32
      %word_32_3144134277 = arith.constant -1150833019 : i32
      %word_32_3435973761 = arith.constant -858993535 : i32
      %raw_state0 = memref.load %state[%zero] : memref<4xf32>
      %state0 = arith.bitcast %raw_state0 : f32 to i32
      %raw_state1 = memref.load %state[%one] : memref<4xf32>
      %state1 = arith.bitcast %raw_state1 : f32 to i32
      %raw_state2 = memref.load %state[%c2] : memref<4xf32>
      %state2 = arith.bitcast %raw_state2 : f32 to i32
      %raw_state3 = memref.load %state[%c3] : memref<4xf32>
      %state3 = arith.bitcast %raw_state3 : f32 to i32
      %offset_low = arith.extui %state2 : i32 to i64
      %offset_high = arith.extui %state3 : i32 to i64
      %offset_high_shifted = arith.shli %offset_high, %word_64_32 : i64
      %offset = arith.ori %offset_low, %offset_high_shifted : i64
      %start = arith.shrui %offset, %word_64_2 : i64
      %quartet = arith.divui %i, %c4 : index
      %lane = arith.remui %i, %c4 : index
      %subsequence = arith.remui %quartet, %c221184 : index
      %draw = arith.divui %quartet, %c221184 : index
      %draw64 = arith.index_cast %draw : index to i64
      %counter = arith.addi %start, %draw64 : i64
      %counter_low = arith.trunci %counter : i64 to i32
      %counter_high_shifted = arith.shrui %counter, %word_64_32 : i64
      %counter_high = arith.trunci %counter_high_shifted : i64 to i32
      %subsequence_low = arith.index_cast %subsequence : index to i32
      %p0_wide = arith.extui %counter_low : i32 to i64
      %p0_product = arith.muli %p0_wide, %word_64_3528531795 : i64
      %p0_high_shifted = arith.shrui %p0_product, %word_64_32 : i64
      %p0_high = arith.trunci %p0_high_shifted : i64 to i32
      %p0_low = arith.trunci %p0_product : i64 to i32
      %q0_wide = arith.extui %subsequence_low : i32 to i64
      %q0_product = arith.muli %q0_wide, %word_64_3449720151 : i64
      %q0_high_shifted = arith.shrui %q0_product, %word_64_32 : i64
      %q0_high = arith.trunci %q0_high_shifted : i64 to i32
      %q0_low = arith.trunci %q0_product : i64 to i32
      %x0_mixed = arith.xori %q0_high, %counter_high : i32
      %z0_mixed = arith.xori %p0_high, %word_32_0 : i32
      %x0 = arith.xori %x0_mixed, %state0 : i32
      %z0 = arith.xori %z0_mixed, %state1 : i32
      %key0_0 = arith.addi %state0, %word_32_2654435769 : i32
      %key0_1 = arith.addi %state1, %word_32_3144134277 : i32
      %p1_wide = arith.extui %x0 : i32 to i64
      %p1_product = arith.muli %p1_wide, %word_64_3528531795 : i64
      %p1_high_shifted = arith.shrui %p1_product, %word_64_32 : i64
      %p1_high = arith.trunci %p1_high_shifted : i64 to i32
      %p1_low = arith.trunci %p1_product : i64 to i32
      %q1_wide = arith.extui %z0 : i32 to i64
      %q1_product = arith.muli %q1_wide, %word_64_3449720151 : i64
      %q1_high_shifted = arith.shrui %q1_product, %word_64_32 : i64
      %q1_high = arith.trunci %q1_high_shifted : i64 to i32
      %q1_low = arith.trunci %q1_product : i64 to i32
      %x1_mixed = arith.xori %q1_high, %q0_low : i32
      %z1_mixed = arith.xori %p1_high, %p0_low : i32
      %x1 = arith.xori %x1_mixed, %key0_0 : i32
      %z1 = arith.xori %z1_mixed, %key0_1 : i32
      %key1_0 = arith.addi %key0_0, %word_32_2654435769 : i32
      %key1_1 = arith.addi %key0_1, %word_32_3144134277 : i32
      %p2_wide = arith.extui %x1 : i32 to i64
      %p2_product = arith.muli %p2_wide, %word_64_3528531795 : i64
      %p2_high_shifted = arith.shrui %p2_product, %word_64_32 : i64
      %p2_high = arith.trunci %p2_high_shifted : i64 to i32
      %p2_low = arith.trunci %p2_product : i64 to i32
      %q2_wide = arith.extui %z1 : i32 to i64
      %q2_product = arith.muli %q2_wide, %word_64_3449720151 : i64
      %q2_high_shifted = arith.shrui %q2_product, %word_64_32 : i64
      %q2_high = arith.trunci %q2_high_shifted : i64 to i32
      %q2_low = arith.trunci %q2_product : i64 to i32
      %x2_mixed = arith.xori %q2_high, %q1_low : i32
      %z2_mixed = arith.xori %p2_high, %p1_low : i32
      %x2 = arith.xori %x2_mixed, %key1_0 : i32
      %z2 = arith.xori %z2_mixed, %key1_1 : i32
      %key2_0 = arith.addi %key1_0, %word_32_2654435769 : i32
      %key2_1 = arith.addi %key1_1, %word_32_3144134277 : i32
      %p3_wide = arith.extui %x2 : i32 to i64
      %p3_product = arith.muli %p3_wide, %word_64_3528531795 : i64
      %p3_high_shifted = arith.shrui %p3_product, %word_64_32 : i64
      %p3_high = arith.trunci %p3_high_shifted : i64 to i32
      %p3_low = arith.trunci %p3_product : i64 to i32
      %q3_wide = arith.extui %z2 : i32 to i64
      %q3_product = arith.muli %q3_wide, %word_64_3449720151 : i64
      %q3_high_shifted = arith.shrui %q3_product, %word_64_32 : i64
      %q3_high = arith.trunci %q3_high_shifted : i64 to i32
      %q3_low = arith.trunci %q3_product : i64 to i32
      %x3_mixed = arith.xori %q3_high, %q2_low : i32
      %z3_mixed = arith.xori %p3_high, %p2_low : i32
      %x3 = arith.xori %x3_mixed, %key2_0 : i32
      %z3 = arith.xori %z3_mixed, %key2_1 : i32
      %key3_0 = arith.addi %key2_0, %word_32_2654435769 : i32
      %key3_1 = arith.addi %key2_1, %word_32_3144134277 : i32
      %p4_wide = arith.extui %x3 : i32 to i64
      %p4_product = arith.muli %p4_wide, %word_64_3528531795 : i64
      %p4_high_shifted = arith.shrui %p4_product, %word_64_32 : i64
      %p4_high = arith.trunci %p4_high_shifted : i64 to i32
      %p4_low = arith.trunci %p4_product : i64 to i32
      %q4_wide = arith.extui %z3 : i32 to i64
      %q4_product = arith.muli %q4_wide, %word_64_3449720151 : i64
      %q4_high_shifted = arith.shrui %q4_product, %word_64_32 : i64
      %q4_high = arith.trunci %q4_high_shifted : i64 to i32
      %q4_low = arith.trunci %q4_product : i64 to i32
      %x4_mixed = arith.xori %q4_high, %q3_low : i32
      %z4_mixed = arith.xori %p4_high, %p3_low : i32
      %x4 = arith.xori %x4_mixed, %key3_0 : i32
      %z4 = arith.xori %z4_mixed, %key3_1 : i32
      %key4_0 = arith.addi %key3_0, %word_32_2654435769 : i32
      %key4_1 = arith.addi %key3_1, %word_32_3144134277 : i32
      %p5_wide = arith.extui %x4 : i32 to i64
      %p5_product = arith.muli %p5_wide, %word_64_3528531795 : i64
      %p5_high_shifted = arith.shrui %p5_product, %word_64_32 : i64
      %p5_high = arith.trunci %p5_high_shifted : i64 to i32
      %p5_low = arith.trunci %p5_product : i64 to i32
      %q5_wide = arith.extui %z4 : i32 to i64
      %q5_product = arith.muli %q5_wide, %word_64_3449720151 : i64
      %q5_high_shifted = arith.shrui %q5_product, %word_64_32 : i64
      %q5_high = arith.trunci %q5_high_shifted : i64 to i32
      %q5_low = arith.trunci %q5_product : i64 to i32
      %x5_mixed = arith.xori %q5_high, %q4_low : i32
      %z5_mixed = arith.xori %p5_high, %p4_low : i32
      %x5 = arith.xori %x5_mixed, %key4_0 : i32
      %z5 = arith.xori %z5_mixed, %key4_1 : i32
      %key5_0 = arith.addi %key4_0, %word_32_2654435769 : i32
      %key5_1 = arith.addi %key4_1, %word_32_3144134277 : i32
      %p6_wide = arith.extui %x5 : i32 to i64
      %p6_product = arith.muli %p6_wide, %word_64_3528531795 : i64
      %p6_high_shifted = arith.shrui %p6_product, %word_64_32 : i64
      %p6_high = arith.trunci %p6_high_shifted : i64 to i32
      %p6_low = arith.trunci %p6_product : i64 to i32
      %q6_wide = arith.extui %z5 : i32 to i64
      %q6_product = arith.muli %q6_wide, %word_64_3449720151 : i64
      %q6_high_shifted = arith.shrui %q6_product, %word_64_32 : i64
      %q6_high = arith.trunci %q6_high_shifted : i64 to i32
      %q6_low = arith.trunci %q6_product : i64 to i32
      %x6_mixed = arith.xori %q6_high, %q5_low : i32
      %z6_mixed = arith.xori %p6_high, %p5_low : i32
      %x6 = arith.xori %x6_mixed, %key5_0 : i32
      %z6 = arith.xori %z6_mixed, %key5_1 : i32
      %key6_0 = arith.addi %key5_0, %word_32_2654435769 : i32
      %key6_1 = arith.addi %key5_1, %word_32_3144134277 : i32
      %p7_wide = arith.extui %x6 : i32 to i64
      %p7_product = arith.muli %p7_wide, %word_64_3528531795 : i64
      %p7_high_shifted = arith.shrui %p7_product, %word_64_32 : i64
      %p7_high = arith.trunci %p7_high_shifted : i64 to i32
      %p7_low = arith.trunci %p7_product : i64 to i32
      %q7_wide = arith.extui %z6 : i32 to i64
      %q7_product = arith.muli %q7_wide, %word_64_3449720151 : i64
      %q7_high_shifted = arith.shrui %q7_product, %word_64_32 : i64
      %q7_high = arith.trunci %q7_high_shifted : i64 to i32
      %q7_low = arith.trunci %q7_product : i64 to i32
      %x7_mixed = arith.xori %q7_high, %q6_low : i32
      %z7_mixed = arith.xori %p7_high, %p6_low : i32
      %x7 = arith.xori %x7_mixed, %key6_0 : i32
      %z7 = arith.xori %z7_mixed, %key6_1 : i32
      %key7_0 = arith.addi %key6_0, %word_32_2654435769 : i32
      %key7_1 = arith.addi %key6_1, %word_32_3144134277 : i32
      %p8_wide = arith.extui %x7 : i32 to i64
      %p8_product = arith.muli %p8_wide, %word_64_3528531795 : i64
      %p8_high_shifted = arith.shrui %p8_product, %word_64_32 : i64
      %p8_high = arith.trunci %p8_high_shifted : i64 to i32
      %p8_low = arith.trunci %p8_product : i64 to i32
      %q8_wide = arith.extui %z7 : i32 to i64
      %q8_product = arith.muli %q8_wide, %word_64_3449720151 : i64
      %q8_high_shifted = arith.shrui %q8_product, %word_64_32 : i64
      %q8_high = arith.trunci %q8_high_shifted : i64 to i32
      %q8_low = arith.trunci %q8_product : i64 to i32
      %x8_mixed = arith.xori %q8_high, %q7_low : i32
      %z8_mixed = arith.xori %p8_high, %p7_low : i32
      %x8 = arith.xori %x8_mixed, %key7_0 : i32
      %z8 = arith.xori %z8_mixed, %key7_1 : i32
      %key8_0 = arith.addi %key7_0, %word_32_2654435769 : i32
      %key8_1 = arith.addi %key7_1, %word_32_3144134277 : i32
      %p9_wide = arith.extui %x8 : i32 to i64
      %p9_product = arith.muli %p9_wide, %word_64_3528531795 : i64
      %p9_high_shifted = arith.shrui %p9_product, %word_64_32 : i64
      %p9_high = arith.trunci %p9_high_shifted : i64 to i32
      %p9_low = arith.trunci %p9_product : i64 to i32
      %q9_wide = arith.extui %z8 : i32 to i64
      %q9_product = arith.muli %q9_wide, %word_64_3449720151 : i64
      %q9_high_shifted = arith.shrui %q9_product, %word_64_32 : i64
      %q9_high = arith.trunci %q9_high_shifted : i64 to i32
      %q9_low = arith.trunci %q9_product : i64 to i32
      %x9_mixed = arith.xori %q9_high, %q8_low : i32
      %z9_mixed = arith.xori %p9_high, %p8_low : i32
      %x9 = arith.xori %x9_mixed, %key8_0 : i32
      %z9 = arith.xori %z9_mixed, %key8_1 : i32
      %lane_2 = arith.cmpi eq, %lane, %c2 : index
      %word_lane2 = arith.select %lane_2, %z9, %p9_low : i32
      %lane_1 = arith.cmpi eq, %lane, %one : index
      %word_lane1 = arith.select %lane_1, %q9_low, %word_lane2 : i32
      %lane_0 = arith.cmpi eq, %lane, %zero : index
      %word_lane0 = arith.select %lane_0, %x9, %word_lane1 : i32
      %keep = arith.cmpi ult, %word_lane0, %word_32_3435973761 : i32
      %mask = arith.select %keep, %f3f800000, %f00000000 : f32
      %logit = memref.load %logits[%i] : memref<2097152xf32>
      %column = arith.remui %i, %c16384 : index
      %bias_word = memref.load %bias[%column] : memref<16384xf32>
      %linear = arith.addf %logit, %bias_word : f32
      %masked = arith.mulf %linear, %mask : f32
      %scaled = arith.mulf %masked, %f3fa00000 : f32
      memref.store %scaled, %out[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @rowmax_partial(%dropped: memref<2097152xf32>, %rowmax_p: memref<32768xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    %c256 = arith.constant 256 : index
    %c64 = arith.constant 64 : index
    %fff800000 = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c16384 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c64 step %one iter_args(%acc = %fff800000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %dropped[%element] : memref<2097152xf32>
          %keep = arith.cmpf ole, %w1, %acc : f32
          %next = arith.select %keep, %acc, %w1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax_p[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmax_final(%rowmax_p: memref<32768xf32>, %rowmax: memref<128xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %fff800000 = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %fff800000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowmax_p[%element] : memref<32768xf32>
          %keep = arith.cmpf ole, %x1, %acc : f32
          %next = arith.select %keep, %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_partial(%dropped: memref<2097152xf32>, %rowmax: memref<128xf32>, %rowsum_p: memref<32768xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    %c256 = arith.constant 256 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c16384 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c64 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %dropped[%element] : memref<2097152xf32>
          %grp2 = arith.divui %element, %c16384 : index
          %w3 = memref.load %rowmax[%grp2] : memref<128xf32>
          %v4 = arith.subf %w1, %w3 : f32
          %exp5 = math.exp %v4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next = arith.addf %acc, %exp5 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum_p[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_final(%rowsum_p: memref<32768xf32>, %rowsum: memref<128xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowsum_p[%element] : memref<32768xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize(%dropped: memref<2097152xf32>, %rowmax: memref<128xf32>, %rowsum: memref<128xf32>, %out: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %dropped[%i] : memref<2097152xf32>
      %grp2 = arith.divui %i, %c16384 : index
      %w3 = memref.load %rowmax[%grp2] : memref<128xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %exp5 = math.exp %v4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %w6 = memref.load %rowsum[%grp2] : memref<128xf32>
      %v7 = arith.divf %exp5, %w6 : f32
      memref.store %v7, %out[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }
}
