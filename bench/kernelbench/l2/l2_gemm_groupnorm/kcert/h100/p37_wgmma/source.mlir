module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %weight: memref<4194304xf32>, %bias: memref<4096xf32>, %extra: memref<4096xf32>, %gamma: memref<4096xf32>, %beta: memref<4096xf32>, %out: memref<134217728xf32>, %gemm_rows: index, %gemm_k: index, %norm_rows: index) {
    %c4096 = arith.constant 4096 : index
    %gemm = memref.alloc() : memref<134217728xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c4096, %gemm_k) {kcert.stage = "gemm"} : (memref<33554432xf32>, memref<4194304xf32>, memref<134217728xf32>, index, index, index) -> ()
    func.call @warp_norm(%gemm, %extra, %bias, %gamma, %beta, %out, %norm_rows) {kcert.stage = "warp_norm"} : (memref<134217728xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<134217728xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<33554432xf32>, %b: memref<4194304xf32>, %c: memref<134217728xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<33554432xf32>
          %bv = memref.load %b[%b_index] : memref<4194304xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @warp_norm(%gemm: memref<134217728xf32>, %extra: memref<4096xf32>, %bias: memref<4096xf32>, %gamma: memref<4096xf32>, %beta: memref<4096xf32>, %out: memref<134217728xf32>, %ln_rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %steps = arith.constant 2 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %k_channels = arith.constant 4096 : index
    %affine_size = arith.constant 4096 : index
    %width_word = arith.constant 0x42800000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %row = %zero to %ln_rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %elem_w1 = memref.load %gemm[%sindex0] : memref<134217728xf32>
          %elem_col2 = arith.remui %sindex0, %k_channels : index
          %elem_w3 = memref.load %bias[%elem_col2] : memref<4096xf32>
          %elem_v4 = arith.addf %elem_w1, %elem_w3 : f32
          %elem_neg5 = arith.cmpf ogt, %f00000000, %elem_v4 : f32
          %elem_m6 = arith.mulf %elem_v4, %fbf800000 : f32
          %elem_t7 = arith.select %elem_neg5, %elem_v4, %elem_m6 : f32
          %elem_s8 = math.exp %elem_t7 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d9 = arith.addf %f3f800000, %elem_s8 : f32
          %elem_num10 = arith.select %elem_neg5, %elem_s8, %f3f800000 : f32
          %elem_sg11 = arith.divf %elem_num10, %elem_d9 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v12 = arith.mulf %elem_v4, %elem_sg11 : f32
          %elem_w13 = memref.load %extra[%elem_col2] : memref<4096xf32>
          %elem_v14 = arith.addf %elem_v12, %elem_w13 : f32
          %snext0 = arith.addf %scarry0, %elem_v14 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %elem_w15 = memref.load %gemm[%sindex1] : memref<134217728xf32>
          %elem_col16 = arith.remui %sindex1, %k_channels : index
          %elem_w17 = memref.load %bias[%elem_col16] : memref<4096xf32>
          %elem_v18 = arith.addf %elem_w15, %elem_w17 : f32
          %elem_neg19 = arith.cmpf ogt, %f00000000, %elem_v18 : f32
          %elem_m20 = arith.mulf %elem_v18, %fbf800000 : f32
          %elem_t21 = arith.select %elem_neg19, %elem_v18, %elem_m20 : f32
          %elem_s22 = math.exp %elem_t21 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d23 = arith.addf %f3f800000, %elem_s22 : f32
          %elem_num24 = arith.select %elem_neg19, %elem_s22, %f3f800000 : f32
          %elem_sg25 = arith.divf %elem_num24, %elem_d23 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v26 = arith.mulf %elem_v18, %elem_sg25 : f32
          %elem_w27 = memref.load %extra[%elem_col16] : memref<4096xf32>
          %elem_v28 = arith.addf %elem_v26, %elem_w27 : f32
          %snext1 = arith.addf %scarry1, %elem_v28 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %elem_w29 = memref.load %gemm[%sindex2] : memref<134217728xf32>
          %elem_col30 = arith.remui %sindex2, %k_channels : index
          %elem_w31 = memref.load %bias[%elem_col30] : memref<4096xf32>
          %elem_v32 = arith.addf %elem_w29, %elem_w31 : f32
          %elem_neg33 = arith.cmpf ogt, %f00000000, %elem_v32 : f32
          %elem_m34 = arith.mulf %elem_v32, %fbf800000 : f32
          %elem_t35 = arith.select %elem_neg33, %elem_v32, %elem_m34 : f32
          %elem_s36 = math.exp %elem_t35 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d37 = arith.addf %f3f800000, %elem_s36 : f32
          %elem_num38 = arith.select %elem_neg33, %elem_s36, %f3f800000 : f32
          %elem_sg39 = arith.divf %elem_num38, %elem_d37 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v40 = arith.mulf %elem_v32, %elem_sg39 : f32
          %elem_w41 = memref.load %extra[%elem_col30] : memref<4096xf32>
          %elem_v42 = arith.addf %elem_v40, %elem_w41 : f32
          %snext2 = arith.addf %scarry2, %elem_v42 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %elem_w43 = memref.load %gemm[%sindex3] : memref<134217728xf32>
          %elem_col44 = arith.remui %sindex3, %k_channels : index
          %elem_w45 = memref.load %bias[%elem_col44] : memref<4096xf32>
          %elem_v46 = arith.addf %elem_w43, %elem_w45 : f32
          %elem_neg47 = arith.cmpf ogt, %f00000000, %elem_v46 : f32
          %elem_m48 = arith.mulf %elem_v46, %fbf800000 : f32
          %elem_t49 = arith.select %elem_neg47, %elem_v46, %elem_m48 : f32
          %elem_s50 = math.exp %elem_t49 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d51 = arith.addf %f3f800000, %elem_s50 : f32
          %elem_num52 = arith.select %elem_neg47, %elem_s50, %f3f800000 : f32
          %elem_sg53 = arith.divf %elem_num52, %elem_d51 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v54 = arith.mulf %elem_v46, %elem_sg53 : f32
          %elem_w55 = memref.load %extra[%elem_col44] : memref<4096xf32>
          %elem_v56 = arith.addf %elem_v54, %elem_w55 : f32
          %snext3 = arith.addf %scarry3, %elem_v56 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %elem_w57 = memref.load %gemm[%sindex4] : memref<134217728xf32>
          %elem_col58 = arith.remui %sindex4, %k_channels : index
          %elem_w59 = memref.load %bias[%elem_col58] : memref<4096xf32>
          %elem_v60 = arith.addf %elem_w57, %elem_w59 : f32
          %elem_neg61 = arith.cmpf ogt, %f00000000, %elem_v60 : f32
          %elem_m62 = arith.mulf %elem_v60, %fbf800000 : f32
          %elem_t63 = arith.select %elem_neg61, %elem_v60, %elem_m62 : f32
          %elem_s64 = math.exp %elem_t63 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d65 = arith.addf %f3f800000, %elem_s64 : f32
          %elem_num66 = arith.select %elem_neg61, %elem_s64, %f3f800000 : f32
          %elem_sg67 = arith.divf %elem_num66, %elem_d65 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v68 = arith.mulf %elem_v60, %elem_sg67 : f32
          %elem_w69 = memref.load %extra[%elem_col58] : memref<4096xf32>
          %elem_v70 = arith.addf %elem_v68, %elem_w69 : f32
          %snext4 = arith.addf %scarry4, %elem_v70 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %elem_w71 = memref.load %gemm[%sindex5] : memref<134217728xf32>
          %elem_col72 = arith.remui %sindex5, %k_channels : index
          %elem_w73 = memref.load %bias[%elem_col72] : memref<4096xf32>
          %elem_v74 = arith.addf %elem_w71, %elem_w73 : f32
          %elem_neg75 = arith.cmpf ogt, %f00000000, %elem_v74 : f32
          %elem_m76 = arith.mulf %elem_v74, %fbf800000 : f32
          %elem_t77 = arith.select %elem_neg75, %elem_v74, %elem_m76 : f32
          %elem_s78 = math.exp %elem_t77 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d79 = arith.addf %f3f800000, %elem_s78 : f32
          %elem_num80 = arith.select %elem_neg75, %elem_s78, %f3f800000 : f32
          %elem_sg81 = arith.divf %elem_num80, %elem_d79 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v82 = arith.mulf %elem_v74, %elem_sg81 : f32
          %elem_w83 = memref.load %extra[%elem_col72] : memref<4096xf32>
          %elem_v84 = arith.addf %elem_v82, %elem_w83 : f32
          %snext5 = arith.addf %scarry5, %elem_v84 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %elem_w85 = memref.load %gemm[%sindex6] : memref<134217728xf32>
          %elem_col86 = arith.remui %sindex6, %k_channels : index
          %elem_w87 = memref.load %bias[%elem_col86] : memref<4096xf32>
          %elem_v88 = arith.addf %elem_w85, %elem_w87 : f32
          %elem_neg89 = arith.cmpf ogt, %f00000000, %elem_v88 : f32
          %elem_m90 = arith.mulf %elem_v88, %fbf800000 : f32
          %elem_t91 = arith.select %elem_neg89, %elem_v88, %elem_m90 : f32
          %elem_s92 = math.exp %elem_t91 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d93 = arith.addf %f3f800000, %elem_s92 : f32
          %elem_num94 = arith.select %elem_neg89, %elem_s92, %f3f800000 : f32
          %elem_sg95 = arith.divf %elem_num94, %elem_d93 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v96 = arith.mulf %elem_v88, %elem_sg95 : f32
          %elem_w97 = memref.load %extra[%elem_col86] : memref<4096xf32>
          %elem_v98 = arith.addf %elem_v96, %elem_w97 : f32
          %snext6 = arith.addf %scarry6, %elem_v98 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %elem_w99 = memref.load %gemm[%sindex7] : memref<134217728xf32>
          %elem_col100 = arith.remui %sindex7, %k_channels : index
          %elem_w101 = memref.load %bias[%elem_col100] : memref<4096xf32>
          %elem_v102 = arith.addf %elem_w99, %elem_w101 : f32
          %elem_neg103 = arith.cmpf ogt, %f00000000, %elem_v102 : f32
          %elem_m104 = arith.mulf %elem_v102, %fbf800000 : f32
          %elem_t105 = arith.select %elem_neg103, %elem_v102, %elem_m104 : f32
          %elem_s106 = math.exp %elem_t105 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d107 = arith.addf %f3f800000, %elem_s106 : f32
          %elem_num108 = arith.select %elem_neg103, %elem_s106, %f3f800000 : f32
          %elem_sg109 = arith.divf %elem_num108, %elem_d107 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v110 = arith.mulf %elem_v102, %elem_sg109 : f32
          %elem_w111 = memref.load %extra[%elem_col100] : memref<4096xf32>
          %elem_v112 = arith.addf %elem_v110, %elem_w111 : f32
          %snext7 = arith.addf %scarry7, %elem_v112 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %elem_w113 = memref.load %gemm[%sindex8] : memref<134217728xf32>
          %elem_col114 = arith.remui %sindex8, %k_channels : index
          %elem_w115 = memref.load %bias[%elem_col114] : memref<4096xf32>
          %elem_v116 = arith.addf %elem_w113, %elem_w115 : f32
          %elem_neg117 = arith.cmpf ogt, %f00000000, %elem_v116 : f32
          %elem_m118 = arith.mulf %elem_v116, %fbf800000 : f32
          %elem_t119 = arith.select %elem_neg117, %elem_v116, %elem_m118 : f32
          %elem_s120 = math.exp %elem_t119 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d121 = arith.addf %f3f800000, %elem_s120 : f32
          %elem_num122 = arith.select %elem_neg117, %elem_s120, %f3f800000 : f32
          %elem_sg123 = arith.divf %elem_num122, %elem_d121 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v124 = arith.mulf %elem_v116, %elem_sg123 : f32
          %elem_w125 = memref.load %extra[%elem_col114] : memref<4096xf32>
          %elem_v126 = arith.addf %elem_v124, %elem_w125 : f32
          %snext8 = arith.addf %scarry8, %elem_v126 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %elem_w127 = memref.load %gemm[%sindex9] : memref<134217728xf32>
          %elem_col128 = arith.remui %sindex9, %k_channels : index
          %elem_w129 = memref.load %bias[%elem_col128] : memref<4096xf32>
          %elem_v130 = arith.addf %elem_w127, %elem_w129 : f32
          %elem_neg131 = arith.cmpf ogt, %f00000000, %elem_v130 : f32
          %elem_m132 = arith.mulf %elem_v130, %fbf800000 : f32
          %elem_t133 = arith.select %elem_neg131, %elem_v130, %elem_m132 : f32
          %elem_s134 = math.exp %elem_t133 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d135 = arith.addf %f3f800000, %elem_s134 : f32
          %elem_num136 = arith.select %elem_neg131, %elem_s134, %f3f800000 : f32
          %elem_sg137 = arith.divf %elem_num136, %elem_d135 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v138 = arith.mulf %elem_v130, %elem_sg137 : f32
          %elem_w139 = memref.load %extra[%elem_col128] : memref<4096xf32>
          %elem_v140 = arith.addf %elem_v138, %elem_w139 : f32
          %snext9 = arith.addf %scarry9, %elem_v140 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %elem_w141 = memref.load %gemm[%sindex10] : memref<134217728xf32>
          %elem_col142 = arith.remui %sindex10, %k_channels : index
          %elem_w143 = memref.load %bias[%elem_col142] : memref<4096xf32>
          %elem_v144 = arith.addf %elem_w141, %elem_w143 : f32
          %elem_neg145 = arith.cmpf ogt, %f00000000, %elem_v144 : f32
          %elem_m146 = arith.mulf %elem_v144, %fbf800000 : f32
          %elem_t147 = arith.select %elem_neg145, %elem_v144, %elem_m146 : f32
          %elem_s148 = math.exp %elem_t147 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d149 = arith.addf %f3f800000, %elem_s148 : f32
          %elem_num150 = arith.select %elem_neg145, %elem_s148, %f3f800000 : f32
          %elem_sg151 = arith.divf %elem_num150, %elem_d149 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v152 = arith.mulf %elem_v144, %elem_sg151 : f32
          %elem_w153 = memref.load %extra[%elem_col142] : memref<4096xf32>
          %elem_v154 = arith.addf %elem_v152, %elem_w153 : f32
          %snext10 = arith.addf %scarry10, %elem_v154 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %elem_w155 = memref.load %gemm[%sindex11] : memref<134217728xf32>
          %elem_col156 = arith.remui %sindex11, %k_channels : index
          %elem_w157 = memref.load %bias[%elem_col156] : memref<4096xf32>
          %elem_v158 = arith.addf %elem_w155, %elem_w157 : f32
          %elem_neg159 = arith.cmpf ogt, %f00000000, %elem_v158 : f32
          %elem_m160 = arith.mulf %elem_v158, %fbf800000 : f32
          %elem_t161 = arith.select %elem_neg159, %elem_v158, %elem_m160 : f32
          %elem_s162 = math.exp %elem_t161 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d163 = arith.addf %f3f800000, %elem_s162 : f32
          %elem_num164 = arith.select %elem_neg159, %elem_s162, %f3f800000 : f32
          %elem_sg165 = arith.divf %elem_num164, %elem_d163 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v166 = arith.mulf %elem_v158, %elem_sg165 : f32
          %elem_w167 = memref.load %extra[%elem_col156] : memref<4096xf32>
          %elem_v168 = arith.addf %elem_v166, %elem_w167 : f32
          %snext11 = arith.addf %scarry11, %elem_v168 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %elem_w169 = memref.load %gemm[%sindex12] : memref<134217728xf32>
          %elem_col170 = arith.remui %sindex12, %k_channels : index
          %elem_w171 = memref.load %bias[%elem_col170] : memref<4096xf32>
          %elem_v172 = arith.addf %elem_w169, %elem_w171 : f32
          %elem_neg173 = arith.cmpf ogt, %f00000000, %elem_v172 : f32
          %elem_m174 = arith.mulf %elem_v172, %fbf800000 : f32
          %elem_t175 = arith.select %elem_neg173, %elem_v172, %elem_m174 : f32
          %elem_s176 = math.exp %elem_t175 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d177 = arith.addf %f3f800000, %elem_s176 : f32
          %elem_num178 = arith.select %elem_neg173, %elem_s176, %f3f800000 : f32
          %elem_sg179 = arith.divf %elem_num178, %elem_d177 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v180 = arith.mulf %elem_v172, %elem_sg179 : f32
          %elem_w181 = memref.load %extra[%elem_col170] : memref<4096xf32>
          %elem_v182 = arith.addf %elem_v180, %elem_w181 : f32
          %snext12 = arith.addf %scarry12, %elem_v182 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %elem_w183 = memref.load %gemm[%sindex13] : memref<134217728xf32>
          %elem_col184 = arith.remui %sindex13, %k_channels : index
          %elem_w185 = memref.load %bias[%elem_col184] : memref<4096xf32>
          %elem_v186 = arith.addf %elem_w183, %elem_w185 : f32
          %elem_neg187 = arith.cmpf ogt, %f00000000, %elem_v186 : f32
          %elem_m188 = arith.mulf %elem_v186, %fbf800000 : f32
          %elem_t189 = arith.select %elem_neg187, %elem_v186, %elem_m188 : f32
          %elem_s190 = math.exp %elem_t189 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d191 = arith.addf %f3f800000, %elem_s190 : f32
          %elem_num192 = arith.select %elem_neg187, %elem_s190, %f3f800000 : f32
          %elem_sg193 = arith.divf %elem_num192, %elem_d191 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v194 = arith.mulf %elem_v186, %elem_sg193 : f32
          %elem_w195 = memref.load %extra[%elem_col184] : memref<4096xf32>
          %elem_v196 = arith.addf %elem_v194, %elem_w195 : f32
          %snext13 = arith.addf %scarry13, %elem_v196 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %elem_w197 = memref.load %gemm[%sindex14] : memref<134217728xf32>
          %elem_col198 = arith.remui %sindex14, %k_channels : index
          %elem_w199 = memref.load %bias[%elem_col198] : memref<4096xf32>
          %elem_v200 = arith.addf %elem_w197, %elem_w199 : f32
          %elem_neg201 = arith.cmpf ogt, %f00000000, %elem_v200 : f32
          %elem_m202 = arith.mulf %elem_v200, %fbf800000 : f32
          %elem_t203 = arith.select %elem_neg201, %elem_v200, %elem_m202 : f32
          %elem_s204 = math.exp %elem_t203 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d205 = arith.addf %f3f800000, %elem_s204 : f32
          %elem_num206 = arith.select %elem_neg201, %elem_s204, %f3f800000 : f32
          %elem_sg207 = arith.divf %elem_num206, %elem_d205 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v208 = arith.mulf %elem_v200, %elem_sg207 : f32
          %elem_w209 = memref.load %extra[%elem_col198] : memref<4096xf32>
          %elem_v210 = arith.addf %elem_v208, %elem_w209 : f32
          %snext14 = arith.addf %scarry14, %elem_v210 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %elem_w211 = memref.load %gemm[%sindex15] : memref<134217728xf32>
          %elem_col212 = arith.remui %sindex15, %k_channels : index
          %elem_w213 = memref.load %bias[%elem_col212] : memref<4096xf32>
          %elem_v214 = arith.addf %elem_w211, %elem_w213 : f32
          %elem_neg215 = arith.cmpf ogt, %f00000000, %elem_v214 : f32
          %elem_m216 = arith.mulf %elem_v214, %fbf800000 : f32
          %elem_t217 = arith.select %elem_neg215, %elem_v214, %elem_m216 : f32
          %elem_s218 = math.exp %elem_t217 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d219 = arith.addf %f3f800000, %elem_s218 : f32
          %elem_num220 = arith.select %elem_neg215, %elem_s218, %f3f800000 : f32
          %elem_sg221 = arith.divf %elem_num220, %elem_d219 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v222 = arith.mulf %elem_v214, %elem_sg221 : f32
          %elem_w223 = memref.load %extra[%elem_col212] : memref<4096xf32>
          %elem_v224 = arith.addf %elem_v222, %elem_w223 : f32
          %snext15 = arith.addf %scarry15, %elem_v224 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %elem_w225 = memref.load %gemm[%sindex16] : memref<134217728xf32>
          %elem_col226 = arith.remui %sindex16, %k_channels : index
          %elem_w227 = memref.load %bias[%elem_col226] : memref<4096xf32>
          %elem_v228 = arith.addf %elem_w225, %elem_w227 : f32
          %elem_neg229 = arith.cmpf ogt, %f00000000, %elem_v228 : f32
          %elem_m230 = arith.mulf %elem_v228, %fbf800000 : f32
          %elem_t231 = arith.select %elem_neg229, %elem_v228, %elem_m230 : f32
          %elem_s232 = math.exp %elem_t231 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d233 = arith.addf %f3f800000, %elem_s232 : f32
          %elem_num234 = arith.select %elem_neg229, %elem_s232, %f3f800000 : f32
          %elem_sg235 = arith.divf %elem_num234, %elem_d233 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v236 = arith.mulf %elem_v228, %elem_sg235 : f32
          %elem_w237 = memref.load %extra[%elem_col226] : memref<4096xf32>
          %elem_v238 = arith.addf %elem_v236, %elem_w237 : f32
          %snext16 = arith.addf %scarry16, %elem_v238 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %elem_w239 = memref.load %gemm[%sindex17] : memref<134217728xf32>
          %elem_col240 = arith.remui %sindex17, %k_channels : index
          %elem_w241 = memref.load %bias[%elem_col240] : memref<4096xf32>
          %elem_v242 = arith.addf %elem_w239, %elem_w241 : f32
          %elem_neg243 = arith.cmpf ogt, %f00000000, %elem_v242 : f32
          %elem_m244 = arith.mulf %elem_v242, %fbf800000 : f32
          %elem_t245 = arith.select %elem_neg243, %elem_v242, %elem_m244 : f32
          %elem_s246 = math.exp %elem_t245 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d247 = arith.addf %f3f800000, %elem_s246 : f32
          %elem_num248 = arith.select %elem_neg243, %elem_s246, %f3f800000 : f32
          %elem_sg249 = arith.divf %elem_num248, %elem_d247 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v250 = arith.mulf %elem_v242, %elem_sg249 : f32
          %elem_w251 = memref.load %extra[%elem_col240] : memref<4096xf32>
          %elem_v252 = arith.addf %elem_v250, %elem_w251 : f32
          %snext17 = arith.addf %scarry17, %elem_v252 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %elem_w253 = memref.load %gemm[%sindex18] : memref<134217728xf32>
          %elem_col254 = arith.remui %sindex18, %k_channels : index
          %elem_w255 = memref.load %bias[%elem_col254] : memref<4096xf32>
          %elem_v256 = arith.addf %elem_w253, %elem_w255 : f32
          %elem_neg257 = arith.cmpf ogt, %f00000000, %elem_v256 : f32
          %elem_m258 = arith.mulf %elem_v256, %fbf800000 : f32
          %elem_t259 = arith.select %elem_neg257, %elem_v256, %elem_m258 : f32
          %elem_s260 = math.exp %elem_t259 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d261 = arith.addf %f3f800000, %elem_s260 : f32
          %elem_num262 = arith.select %elem_neg257, %elem_s260, %f3f800000 : f32
          %elem_sg263 = arith.divf %elem_num262, %elem_d261 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v264 = arith.mulf %elem_v256, %elem_sg263 : f32
          %elem_w265 = memref.load %extra[%elem_col254] : memref<4096xf32>
          %elem_v266 = arith.addf %elem_v264, %elem_w265 : f32
          %snext18 = arith.addf %scarry18, %elem_v266 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %elem_w267 = memref.load %gemm[%sindex19] : memref<134217728xf32>
          %elem_col268 = arith.remui %sindex19, %k_channels : index
          %elem_w269 = memref.load %bias[%elem_col268] : memref<4096xf32>
          %elem_v270 = arith.addf %elem_w267, %elem_w269 : f32
          %elem_neg271 = arith.cmpf ogt, %f00000000, %elem_v270 : f32
          %elem_m272 = arith.mulf %elem_v270, %fbf800000 : f32
          %elem_t273 = arith.select %elem_neg271, %elem_v270, %elem_m272 : f32
          %elem_s274 = math.exp %elem_t273 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d275 = arith.addf %f3f800000, %elem_s274 : f32
          %elem_num276 = arith.select %elem_neg271, %elem_s274, %f3f800000 : f32
          %elem_sg277 = arith.divf %elem_num276, %elem_d275 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v278 = arith.mulf %elem_v270, %elem_sg277 : f32
          %elem_w279 = memref.load %extra[%elem_col268] : memref<4096xf32>
          %elem_v280 = arith.addf %elem_v278, %elem_w279 : f32
          %snext19 = arith.addf %scarry19, %elem_v280 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %elem_w281 = memref.load %gemm[%sindex20] : memref<134217728xf32>
          %elem_col282 = arith.remui %sindex20, %k_channels : index
          %elem_w283 = memref.load %bias[%elem_col282] : memref<4096xf32>
          %elem_v284 = arith.addf %elem_w281, %elem_w283 : f32
          %elem_neg285 = arith.cmpf ogt, %f00000000, %elem_v284 : f32
          %elem_m286 = arith.mulf %elem_v284, %fbf800000 : f32
          %elem_t287 = arith.select %elem_neg285, %elem_v284, %elem_m286 : f32
          %elem_s288 = math.exp %elem_t287 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d289 = arith.addf %f3f800000, %elem_s288 : f32
          %elem_num290 = arith.select %elem_neg285, %elem_s288, %f3f800000 : f32
          %elem_sg291 = arith.divf %elem_num290, %elem_d289 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v292 = arith.mulf %elem_v284, %elem_sg291 : f32
          %elem_w293 = memref.load %extra[%elem_col282] : memref<4096xf32>
          %elem_v294 = arith.addf %elem_v292, %elem_w293 : f32
          %snext20 = arith.addf %scarry20, %elem_v294 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %elem_w295 = memref.load %gemm[%sindex21] : memref<134217728xf32>
          %elem_col296 = arith.remui %sindex21, %k_channels : index
          %elem_w297 = memref.load %bias[%elem_col296] : memref<4096xf32>
          %elem_v298 = arith.addf %elem_w295, %elem_w297 : f32
          %elem_neg299 = arith.cmpf ogt, %f00000000, %elem_v298 : f32
          %elem_m300 = arith.mulf %elem_v298, %fbf800000 : f32
          %elem_t301 = arith.select %elem_neg299, %elem_v298, %elem_m300 : f32
          %elem_s302 = math.exp %elem_t301 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d303 = arith.addf %f3f800000, %elem_s302 : f32
          %elem_num304 = arith.select %elem_neg299, %elem_s302, %f3f800000 : f32
          %elem_sg305 = arith.divf %elem_num304, %elem_d303 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v306 = arith.mulf %elem_v298, %elem_sg305 : f32
          %elem_w307 = memref.load %extra[%elem_col296] : memref<4096xf32>
          %elem_v308 = arith.addf %elem_v306, %elem_w307 : f32
          %snext21 = arith.addf %scarry21, %elem_v308 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %elem_w309 = memref.load %gemm[%sindex22] : memref<134217728xf32>
          %elem_col310 = arith.remui %sindex22, %k_channels : index
          %elem_w311 = memref.load %bias[%elem_col310] : memref<4096xf32>
          %elem_v312 = arith.addf %elem_w309, %elem_w311 : f32
          %elem_neg313 = arith.cmpf ogt, %f00000000, %elem_v312 : f32
          %elem_m314 = arith.mulf %elem_v312, %fbf800000 : f32
          %elem_t315 = arith.select %elem_neg313, %elem_v312, %elem_m314 : f32
          %elem_s316 = math.exp %elem_t315 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d317 = arith.addf %f3f800000, %elem_s316 : f32
          %elem_num318 = arith.select %elem_neg313, %elem_s316, %f3f800000 : f32
          %elem_sg319 = arith.divf %elem_num318, %elem_d317 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v320 = arith.mulf %elem_v312, %elem_sg319 : f32
          %elem_w321 = memref.load %extra[%elem_col310] : memref<4096xf32>
          %elem_v322 = arith.addf %elem_v320, %elem_w321 : f32
          %snext22 = arith.addf %scarry22, %elem_v322 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %elem_w323 = memref.load %gemm[%sindex23] : memref<134217728xf32>
          %elem_col324 = arith.remui %sindex23, %k_channels : index
          %elem_w325 = memref.load %bias[%elem_col324] : memref<4096xf32>
          %elem_v326 = arith.addf %elem_w323, %elem_w325 : f32
          %elem_neg327 = arith.cmpf ogt, %f00000000, %elem_v326 : f32
          %elem_m328 = arith.mulf %elem_v326, %fbf800000 : f32
          %elem_t329 = arith.select %elem_neg327, %elem_v326, %elem_m328 : f32
          %elem_s330 = math.exp %elem_t329 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d331 = arith.addf %f3f800000, %elem_s330 : f32
          %elem_num332 = arith.select %elem_neg327, %elem_s330, %f3f800000 : f32
          %elem_sg333 = arith.divf %elem_num332, %elem_d331 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v334 = arith.mulf %elem_v326, %elem_sg333 : f32
          %elem_w335 = memref.load %extra[%elem_col324] : memref<4096xf32>
          %elem_v336 = arith.addf %elem_v334, %elem_w335 : f32
          %snext23 = arith.addf %scarry23, %elem_v336 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %elem_w337 = memref.load %gemm[%sindex24] : memref<134217728xf32>
          %elem_col338 = arith.remui %sindex24, %k_channels : index
          %elem_w339 = memref.load %bias[%elem_col338] : memref<4096xf32>
          %elem_v340 = arith.addf %elem_w337, %elem_w339 : f32
          %elem_neg341 = arith.cmpf ogt, %f00000000, %elem_v340 : f32
          %elem_m342 = arith.mulf %elem_v340, %fbf800000 : f32
          %elem_t343 = arith.select %elem_neg341, %elem_v340, %elem_m342 : f32
          %elem_s344 = math.exp %elem_t343 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d345 = arith.addf %f3f800000, %elem_s344 : f32
          %elem_num346 = arith.select %elem_neg341, %elem_s344, %f3f800000 : f32
          %elem_sg347 = arith.divf %elem_num346, %elem_d345 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v348 = arith.mulf %elem_v340, %elem_sg347 : f32
          %elem_w349 = memref.load %extra[%elem_col338] : memref<4096xf32>
          %elem_v350 = arith.addf %elem_v348, %elem_w349 : f32
          %snext24 = arith.addf %scarry24, %elem_v350 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %elem_w351 = memref.load %gemm[%sindex25] : memref<134217728xf32>
          %elem_col352 = arith.remui %sindex25, %k_channels : index
          %elem_w353 = memref.load %bias[%elem_col352] : memref<4096xf32>
          %elem_v354 = arith.addf %elem_w351, %elem_w353 : f32
          %elem_neg355 = arith.cmpf ogt, %f00000000, %elem_v354 : f32
          %elem_m356 = arith.mulf %elem_v354, %fbf800000 : f32
          %elem_t357 = arith.select %elem_neg355, %elem_v354, %elem_m356 : f32
          %elem_s358 = math.exp %elem_t357 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d359 = arith.addf %f3f800000, %elem_s358 : f32
          %elem_num360 = arith.select %elem_neg355, %elem_s358, %f3f800000 : f32
          %elem_sg361 = arith.divf %elem_num360, %elem_d359 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v362 = arith.mulf %elem_v354, %elem_sg361 : f32
          %elem_w363 = memref.load %extra[%elem_col352] : memref<4096xf32>
          %elem_v364 = arith.addf %elem_v362, %elem_w363 : f32
          %snext25 = arith.addf %scarry25, %elem_v364 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %elem_w365 = memref.load %gemm[%sindex26] : memref<134217728xf32>
          %elem_col366 = arith.remui %sindex26, %k_channels : index
          %elem_w367 = memref.load %bias[%elem_col366] : memref<4096xf32>
          %elem_v368 = arith.addf %elem_w365, %elem_w367 : f32
          %elem_neg369 = arith.cmpf ogt, %f00000000, %elem_v368 : f32
          %elem_m370 = arith.mulf %elem_v368, %fbf800000 : f32
          %elem_t371 = arith.select %elem_neg369, %elem_v368, %elem_m370 : f32
          %elem_s372 = math.exp %elem_t371 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d373 = arith.addf %f3f800000, %elem_s372 : f32
          %elem_num374 = arith.select %elem_neg369, %elem_s372, %f3f800000 : f32
          %elem_sg375 = arith.divf %elem_num374, %elem_d373 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v376 = arith.mulf %elem_v368, %elem_sg375 : f32
          %elem_w377 = memref.load %extra[%elem_col366] : memref<4096xf32>
          %elem_v378 = arith.addf %elem_v376, %elem_w377 : f32
          %snext26 = arith.addf %scarry26, %elem_v378 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %elem_w379 = memref.load %gemm[%sindex27] : memref<134217728xf32>
          %elem_col380 = arith.remui %sindex27, %k_channels : index
          %elem_w381 = memref.load %bias[%elem_col380] : memref<4096xf32>
          %elem_v382 = arith.addf %elem_w379, %elem_w381 : f32
          %elem_neg383 = arith.cmpf ogt, %f00000000, %elem_v382 : f32
          %elem_m384 = arith.mulf %elem_v382, %fbf800000 : f32
          %elem_t385 = arith.select %elem_neg383, %elem_v382, %elem_m384 : f32
          %elem_s386 = math.exp %elem_t385 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d387 = arith.addf %f3f800000, %elem_s386 : f32
          %elem_num388 = arith.select %elem_neg383, %elem_s386, %f3f800000 : f32
          %elem_sg389 = arith.divf %elem_num388, %elem_d387 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v390 = arith.mulf %elem_v382, %elem_sg389 : f32
          %elem_w391 = memref.load %extra[%elem_col380] : memref<4096xf32>
          %elem_v392 = arith.addf %elem_v390, %elem_w391 : f32
          %snext27 = arith.addf %scarry27, %elem_v392 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %elem_w393 = memref.load %gemm[%sindex28] : memref<134217728xf32>
          %elem_col394 = arith.remui %sindex28, %k_channels : index
          %elem_w395 = memref.load %bias[%elem_col394] : memref<4096xf32>
          %elem_v396 = arith.addf %elem_w393, %elem_w395 : f32
          %elem_neg397 = arith.cmpf ogt, %f00000000, %elem_v396 : f32
          %elem_m398 = arith.mulf %elem_v396, %fbf800000 : f32
          %elem_t399 = arith.select %elem_neg397, %elem_v396, %elem_m398 : f32
          %elem_s400 = math.exp %elem_t399 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d401 = arith.addf %f3f800000, %elem_s400 : f32
          %elem_num402 = arith.select %elem_neg397, %elem_s400, %f3f800000 : f32
          %elem_sg403 = arith.divf %elem_num402, %elem_d401 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v404 = arith.mulf %elem_v396, %elem_sg403 : f32
          %elem_w405 = memref.load %extra[%elem_col394] : memref<4096xf32>
          %elem_v406 = arith.addf %elem_v404, %elem_w405 : f32
          %snext28 = arith.addf %scarry28, %elem_v406 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %elem_w407 = memref.load %gemm[%sindex29] : memref<134217728xf32>
          %elem_col408 = arith.remui %sindex29, %k_channels : index
          %elem_w409 = memref.load %bias[%elem_col408] : memref<4096xf32>
          %elem_v410 = arith.addf %elem_w407, %elem_w409 : f32
          %elem_neg411 = arith.cmpf ogt, %f00000000, %elem_v410 : f32
          %elem_m412 = arith.mulf %elem_v410, %fbf800000 : f32
          %elem_t413 = arith.select %elem_neg411, %elem_v410, %elem_m412 : f32
          %elem_s414 = math.exp %elem_t413 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d415 = arith.addf %f3f800000, %elem_s414 : f32
          %elem_num416 = arith.select %elem_neg411, %elem_s414, %f3f800000 : f32
          %elem_sg417 = arith.divf %elem_num416, %elem_d415 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v418 = arith.mulf %elem_v410, %elem_sg417 : f32
          %elem_w419 = memref.load %extra[%elem_col408] : memref<4096xf32>
          %elem_v420 = arith.addf %elem_v418, %elem_w419 : f32
          %snext29 = arith.addf %scarry29, %elem_v420 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %elem_w421 = memref.load %gemm[%sindex30] : memref<134217728xf32>
          %elem_col422 = arith.remui %sindex30, %k_channels : index
          %elem_w423 = memref.load %bias[%elem_col422] : memref<4096xf32>
          %elem_v424 = arith.addf %elem_w421, %elem_w423 : f32
          %elem_neg425 = arith.cmpf ogt, %f00000000, %elem_v424 : f32
          %elem_m426 = arith.mulf %elem_v424, %fbf800000 : f32
          %elem_t427 = arith.select %elem_neg425, %elem_v424, %elem_m426 : f32
          %elem_s428 = math.exp %elem_t427 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d429 = arith.addf %f3f800000, %elem_s428 : f32
          %elem_num430 = arith.select %elem_neg425, %elem_s428, %f3f800000 : f32
          %elem_sg431 = arith.divf %elem_num430, %elem_d429 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v432 = arith.mulf %elem_v424, %elem_sg431 : f32
          %elem_w433 = memref.load %extra[%elem_col422] : memref<4096xf32>
          %elem_v434 = arith.addf %elem_v432, %elem_w433 : f32
          %snext30 = arith.addf %scarry30, %elem_v434 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %elem_w435 = memref.load %gemm[%sindex31] : memref<134217728xf32>
          %elem_col436 = arith.remui %sindex31, %k_channels : index
          %elem_w437 = memref.load %bias[%elem_col436] : memref<4096xf32>
          %elem_v438 = arith.addf %elem_w435, %elem_w437 : f32
          %elem_neg439 = arith.cmpf ogt, %f00000000, %elem_v438 : f32
          %elem_m440 = arith.mulf %elem_v438, %fbf800000 : f32
          %elem_t441 = arith.select %elem_neg439, %elem_v438, %elem_m440 : f32
          %elem_s442 = math.exp %elem_t441 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d443 = arith.addf %f3f800000, %elem_s442 : f32
          %elem_num444 = arith.select %elem_neg439, %elem_s442, %f3f800000 : f32
          %elem_sg445 = arith.divf %elem_num444, %elem_d443 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v446 = arith.mulf %elem_v438, %elem_sg445 : f32
          %elem_w447 = memref.load %extra[%elem_col436] : memref<4096xf32>
          %elem_v448 = arith.addf %elem_v446, %elem_w447 : f32
          %snext31 = arith.addf %scarry31, %elem_v448 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15, %snext16, %snext17, %snext18, %snext19, %snext20, %snext21, %snext22, %snext23, %snext24, %snext25, %snext26, %snext27, %snext28, %snext29, %snext30, %snext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult16 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult17 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult18 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult19 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult20 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult21 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult22 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult23 : f32
        %sumtree0_8 = arith.addf %sresult8, %sresult24 : f32
        %sumtree0_9 = arith.addf %sresult9, %sresult25 : f32
        %sumtree0_10 = arith.addf %sresult10, %sresult26 : f32
        %sumtree0_11 = arith.addf %sresult11, %sresult27 : f32
        %sumtree0_12 = arith.addf %sresult12, %sresult28 : f32
        %sumtree0_13 = arith.addf %sresult13, %sresult29 : f32
        %sumtree0_14 = arith.addf %sresult14, %sresult30 : f32
        %sumtree0_15 = arith.addf %sresult15, %sresult31 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_8 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_9 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_10 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_11 : f32
        %sumtree1_4 = arith.addf %sumtree0_4, %sumtree0_12 : f32
        %sumtree1_5 = arith.addf %sumtree0_5, %sumtree0_13 : f32
        %sumtree1_6 = arith.addf %sumtree0_6, %sumtree0_14 : f32
        %sumtree1_7 = arith.addf %sumtree0_7, %sumtree0_15 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_4 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_5 : f32
        %sumtree2_2 = arith.addf %sumtree1_2, %sumtree1_6 : f32
        %sumtree2_3 = arith.addf %sumtree1_3, %sumtree1_7 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_2 : f32
        %sumtree3_1 = arith.addf %sumtree2_1, %sumtree2_3 : f32
        %sumtree4_0 = arith.addf %sumtree3_0, %sumtree3_1 : f32
        %mean = arith.divf %sumtree4_0, %width_word : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %elem_w449 = memref.load %gemm[%qindex0] : memref<134217728xf32>
          %elem_col450 = arith.remui %qindex0, %k_channels : index
          %elem_w451 = memref.load %bias[%elem_col450] : memref<4096xf32>
          %elem_v452 = arith.addf %elem_w449, %elem_w451 : f32
          %elem_neg453 = arith.cmpf ogt, %f00000000, %elem_v452 : f32
          %elem_m454 = arith.mulf %elem_v452, %fbf800000 : f32
          %elem_t455 = arith.select %elem_neg453, %elem_v452, %elem_m454 : f32
          %elem_s456 = math.exp %elem_t455 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d457 = arith.addf %f3f800000, %elem_s456 : f32
          %elem_num458 = arith.select %elem_neg453, %elem_s456, %f3f800000 : f32
          %elem_sg459 = arith.divf %elem_num458, %elem_d457 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v460 = arith.mulf %elem_v452, %elem_sg459 : f32
          %elem_w461 = memref.load %extra[%elem_col450] : memref<4096xf32>
          %elem_v462 = arith.addf %elem_v460, %elem_w461 : f32
          %qdelta0 = arith.subf %elem_v462, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %elem_w463 = memref.load %gemm[%qindex1] : memref<134217728xf32>
          %elem_col464 = arith.remui %qindex1, %k_channels : index
          %elem_w465 = memref.load %bias[%elem_col464] : memref<4096xf32>
          %elem_v466 = arith.addf %elem_w463, %elem_w465 : f32
          %elem_neg467 = arith.cmpf ogt, %f00000000, %elem_v466 : f32
          %elem_m468 = arith.mulf %elem_v466, %fbf800000 : f32
          %elem_t469 = arith.select %elem_neg467, %elem_v466, %elem_m468 : f32
          %elem_s470 = math.exp %elem_t469 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d471 = arith.addf %f3f800000, %elem_s470 : f32
          %elem_num472 = arith.select %elem_neg467, %elem_s470, %f3f800000 : f32
          %elem_sg473 = arith.divf %elem_num472, %elem_d471 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v474 = arith.mulf %elem_v466, %elem_sg473 : f32
          %elem_w475 = memref.load %extra[%elem_col464] : memref<4096xf32>
          %elem_v476 = arith.addf %elem_v474, %elem_w475 : f32
          %qdelta1 = arith.subf %elem_v476, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %elem_w477 = memref.load %gemm[%qindex2] : memref<134217728xf32>
          %elem_col478 = arith.remui %qindex2, %k_channels : index
          %elem_w479 = memref.load %bias[%elem_col478] : memref<4096xf32>
          %elem_v480 = arith.addf %elem_w477, %elem_w479 : f32
          %elem_neg481 = arith.cmpf ogt, %f00000000, %elem_v480 : f32
          %elem_m482 = arith.mulf %elem_v480, %fbf800000 : f32
          %elem_t483 = arith.select %elem_neg481, %elem_v480, %elem_m482 : f32
          %elem_s484 = math.exp %elem_t483 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d485 = arith.addf %f3f800000, %elem_s484 : f32
          %elem_num486 = arith.select %elem_neg481, %elem_s484, %f3f800000 : f32
          %elem_sg487 = arith.divf %elem_num486, %elem_d485 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v488 = arith.mulf %elem_v480, %elem_sg487 : f32
          %elem_w489 = memref.load %extra[%elem_col478] : memref<4096xf32>
          %elem_v490 = arith.addf %elem_v488, %elem_w489 : f32
          %qdelta2 = arith.subf %elem_v490, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %elem_w491 = memref.load %gemm[%qindex3] : memref<134217728xf32>
          %elem_col492 = arith.remui %qindex3, %k_channels : index
          %elem_w493 = memref.load %bias[%elem_col492] : memref<4096xf32>
          %elem_v494 = arith.addf %elem_w491, %elem_w493 : f32
          %elem_neg495 = arith.cmpf ogt, %f00000000, %elem_v494 : f32
          %elem_m496 = arith.mulf %elem_v494, %fbf800000 : f32
          %elem_t497 = arith.select %elem_neg495, %elem_v494, %elem_m496 : f32
          %elem_s498 = math.exp %elem_t497 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d499 = arith.addf %f3f800000, %elem_s498 : f32
          %elem_num500 = arith.select %elem_neg495, %elem_s498, %f3f800000 : f32
          %elem_sg501 = arith.divf %elem_num500, %elem_d499 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v502 = arith.mulf %elem_v494, %elem_sg501 : f32
          %elem_w503 = memref.load %extra[%elem_col492] : memref<4096xf32>
          %elem_v504 = arith.addf %elem_v502, %elem_w503 : f32
          %qdelta3 = arith.subf %elem_v504, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %elem_w505 = memref.load %gemm[%qindex4] : memref<134217728xf32>
          %elem_col506 = arith.remui %qindex4, %k_channels : index
          %elem_w507 = memref.load %bias[%elem_col506] : memref<4096xf32>
          %elem_v508 = arith.addf %elem_w505, %elem_w507 : f32
          %elem_neg509 = arith.cmpf ogt, %f00000000, %elem_v508 : f32
          %elem_m510 = arith.mulf %elem_v508, %fbf800000 : f32
          %elem_t511 = arith.select %elem_neg509, %elem_v508, %elem_m510 : f32
          %elem_s512 = math.exp %elem_t511 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d513 = arith.addf %f3f800000, %elem_s512 : f32
          %elem_num514 = arith.select %elem_neg509, %elem_s512, %f3f800000 : f32
          %elem_sg515 = arith.divf %elem_num514, %elem_d513 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v516 = arith.mulf %elem_v508, %elem_sg515 : f32
          %elem_w517 = memref.load %extra[%elem_col506] : memref<4096xf32>
          %elem_v518 = arith.addf %elem_v516, %elem_w517 : f32
          %qdelta4 = arith.subf %elem_v518, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %elem_w519 = memref.load %gemm[%qindex5] : memref<134217728xf32>
          %elem_col520 = arith.remui %qindex5, %k_channels : index
          %elem_w521 = memref.load %bias[%elem_col520] : memref<4096xf32>
          %elem_v522 = arith.addf %elem_w519, %elem_w521 : f32
          %elem_neg523 = arith.cmpf ogt, %f00000000, %elem_v522 : f32
          %elem_m524 = arith.mulf %elem_v522, %fbf800000 : f32
          %elem_t525 = arith.select %elem_neg523, %elem_v522, %elem_m524 : f32
          %elem_s526 = math.exp %elem_t525 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d527 = arith.addf %f3f800000, %elem_s526 : f32
          %elem_num528 = arith.select %elem_neg523, %elem_s526, %f3f800000 : f32
          %elem_sg529 = arith.divf %elem_num528, %elem_d527 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v530 = arith.mulf %elem_v522, %elem_sg529 : f32
          %elem_w531 = memref.load %extra[%elem_col520] : memref<4096xf32>
          %elem_v532 = arith.addf %elem_v530, %elem_w531 : f32
          %qdelta5 = arith.subf %elem_v532, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %elem_w533 = memref.load %gemm[%qindex6] : memref<134217728xf32>
          %elem_col534 = arith.remui %qindex6, %k_channels : index
          %elem_w535 = memref.load %bias[%elem_col534] : memref<4096xf32>
          %elem_v536 = arith.addf %elem_w533, %elem_w535 : f32
          %elem_neg537 = arith.cmpf ogt, %f00000000, %elem_v536 : f32
          %elem_m538 = arith.mulf %elem_v536, %fbf800000 : f32
          %elem_t539 = arith.select %elem_neg537, %elem_v536, %elem_m538 : f32
          %elem_s540 = math.exp %elem_t539 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d541 = arith.addf %f3f800000, %elem_s540 : f32
          %elem_num542 = arith.select %elem_neg537, %elem_s540, %f3f800000 : f32
          %elem_sg543 = arith.divf %elem_num542, %elem_d541 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v544 = arith.mulf %elem_v536, %elem_sg543 : f32
          %elem_w545 = memref.load %extra[%elem_col534] : memref<4096xf32>
          %elem_v546 = arith.addf %elem_v544, %elem_w545 : f32
          %qdelta6 = arith.subf %elem_v546, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %elem_w547 = memref.load %gemm[%qindex7] : memref<134217728xf32>
          %elem_col548 = arith.remui %qindex7, %k_channels : index
          %elem_w549 = memref.load %bias[%elem_col548] : memref<4096xf32>
          %elem_v550 = arith.addf %elem_w547, %elem_w549 : f32
          %elem_neg551 = arith.cmpf ogt, %f00000000, %elem_v550 : f32
          %elem_m552 = arith.mulf %elem_v550, %fbf800000 : f32
          %elem_t553 = arith.select %elem_neg551, %elem_v550, %elem_m552 : f32
          %elem_s554 = math.exp %elem_t553 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d555 = arith.addf %f3f800000, %elem_s554 : f32
          %elem_num556 = arith.select %elem_neg551, %elem_s554, %f3f800000 : f32
          %elem_sg557 = arith.divf %elem_num556, %elem_d555 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v558 = arith.mulf %elem_v550, %elem_sg557 : f32
          %elem_w559 = memref.load %extra[%elem_col548] : memref<4096xf32>
          %elem_v560 = arith.addf %elem_v558, %elem_w559 : f32
          %qdelta7 = arith.subf %elem_v560, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %elem_w561 = memref.load %gemm[%qindex8] : memref<134217728xf32>
          %elem_col562 = arith.remui %qindex8, %k_channels : index
          %elem_w563 = memref.load %bias[%elem_col562] : memref<4096xf32>
          %elem_v564 = arith.addf %elem_w561, %elem_w563 : f32
          %elem_neg565 = arith.cmpf ogt, %f00000000, %elem_v564 : f32
          %elem_m566 = arith.mulf %elem_v564, %fbf800000 : f32
          %elem_t567 = arith.select %elem_neg565, %elem_v564, %elem_m566 : f32
          %elem_s568 = math.exp %elem_t567 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d569 = arith.addf %f3f800000, %elem_s568 : f32
          %elem_num570 = arith.select %elem_neg565, %elem_s568, %f3f800000 : f32
          %elem_sg571 = arith.divf %elem_num570, %elem_d569 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v572 = arith.mulf %elem_v564, %elem_sg571 : f32
          %elem_w573 = memref.load %extra[%elem_col562] : memref<4096xf32>
          %elem_v574 = arith.addf %elem_v572, %elem_w573 : f32
          %qdelta8 = arith.subf %elem_v574, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %elem_w575 = memref.load %gemm[%qindex9] : memref<134217728xf32>
          %elem_col576 = arith.remui %qindex9, %k_channels : index
          %elem_w577 = memref.load %bias[%elem_col576] : memref<4096xf32>
          %elem_v578 = arith.addf %elem_w575, %elem_w577 : f32
          %elem_neg579 = arith.cmpf ogt, %f00000000, %elem_v578 : f32
          %elem_m580 = arith.mulf %elem_v578, %fbf800000 : f32
          %elem_t581 = arith.select %elem_neg579, %elem_v578, %elem_m580 : f32
          %elem_s582 = math.exp %elem_t581 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d583 = arith.addf %f3f800000, %elem_s582 : f32
          %elem_num584 = arith.select %elem_neg579, %elem_s582, %f3f800000 : f32
          %elem_sg585 = arith.divf %elem_num584, %elem_d583 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v586 = arith.mulf %elem_v578, %elem_sg585 : f32
          %elem_w587 = memref.load %extra[%elem_col576] : memref<4096xf32>
          %elem_v588 = arith.addf %elem_v586, %elem_w587 : f32
          %qdelta9 = arith.subf %elem_v588, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %elem_w589 = memref.load %gemm[%qindex10] : memref<134217728xf32>
          %elem_col590 = arith.remui %qindex10, %k_channels : index
          %elem_w591 = memref.load %bias[%elem_col590] : memref<4096xf32>
          %elem_v592 = arith.addf %elem_w589, %elem_w591 : f32
          %elem_neg593 = arith.cmpf ogt, %f00000000, %elem_v592 : f32
          %elem_m594 = arith.mulf %elem_v592, %fbf800000 : f32
          %elem_t595 = arith.select %elem_neg593, %elem_v592, %elem_m594 : f32
          %elem_s596 = math.exp %elem_t595 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d597 = arith.addf %f3f800000, %elem_s596 : f32
          %elem_num598 = arith.select %elem_neg593, %elem_s596, %f3f800000 : f32
          %elem_sg599 = arith.divf %elem_num598, %elem_d597 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v600 = arith.mulf %elem_v592, %elem_sg599 : f32
          %elem_w601 = memref.load %extra[%elem_col590] : memref<4096xf32>
          %elem_v602 = arith.addf %elem_v600, %elem_w601 : f32
          %qdelta10 = arith.subf %elem_v602, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %elem_w603 = memref.load %gemm[%qindex11] : memref<134217728xf32>
          %elem_col604 = arith.remui %qindex11, %k_channels : index
          %elem_w605 = memref.load %bias[%elem_col604] : memref<4096xf32>
          %elem_v606 = arith.addf %elem_w603, %elem_w605 : f32
          %elem_neg607 = arith.cmpf ogt, %f00000000, %elem_v606 : f32
          %elem_m608 = arith.mulf %elem_v606, %fbf800000 : f32
          %elem_t609 = arith.select %elem_neg607, %elem_v606, %elem_m608 : f32
          %elem_s610 = math.exp %elem_t609 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d611 = arith.addf %f3f800000, %elem_s610 : f32
          %elem_num612 = arith.select %elem_neg607, %elem_s610, %f3f800000 : f32
          %elem_sg613 = arith.divf %elem_num612, %elem_d611 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v614 = arith.mulf %elem_v606, %elem_sg613 : f32
          %elem_w615 = memref.load %extra[%elem_col604] : memref<4096xf32>
          %elem_v616 = arith.addf %elem_v614, %elem_w615 : f32
          %qdelta11 = arith.subf %elem_v616, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %elem_w617 = memref.load %gemm[%qindex12] : memref<134217728xf32>
          %elem_col618 = arith.remui %qindex12, %k_channels : index
          %elem_w619 = memref.load %bias[%elem_col618] : memref<4096xf32>
          %elem_v620 = arith.addf %elem_w617, %elem_w619 : f32
          %elem_neg621 = arith.cmpf ogt, %f00000000, %elem_v620 : f32
          %elem_m622 = arith.mulf %elem_v620, %fbf800000 : f32
          %elem_t623 = arith.select %elem_neg621, %elem_v620, %elem_m622 : f32
          %elem_s624 = math.exp %elem_t623 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d625 = arith.addf %f3f800000, %elem_s624 : f32
          %elem_num626 = arith.select %elem_neg621, %elem_s624, %f3f800000 : f32
          %elem_sg627 = arith.divf %elem_num626, %elem_d625 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v628 = arith.mulf %elem_v620, %elem_sg627 : f32
          %elem_w629 = memref.load %extra[%elem_col618] : memref<4096xf32>
          %elem_v630 = arith.addf %elem_v628, %elem_w629 : f32
          %qdelta12 = arith.subf %elem_v630, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %elem_w631 = memref.load %gemm[%qindex13] : memref<134217728xf32>
          %elem_col632 = arith.remui %qindex13, %k_channels : index
          %elem_w633 = memref.load %bias[%elem_col632] : memref<4096xf32>
          %elem_v634 = arith.addf %elem_w631, %elem_w633 : f32
          %elem_neg635 = arith.cmpf ogt, %f00000000, %elem_v634 : f32
          %elem_m636 = arith.mulf %elem_v634, %fbf800000 : f32
          %elem_t637 = arith.select %elem_neg635, %elem_v634, %elem_m636 : f32
          %elem_s638 = math.exp %elem_t637 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d639 = arith.addf %f3f800000, %elem_s638 : f32
          %elem_num640 = arith.select %elem_neg635, %elem_s638, %f3f800000 : f32
          %elem_sg641 = arith.divf %elem_num640, %elem_d639 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v642 = arith.mulf %elem_v634, %elem_sg641 : f32
          %elem_w643 = memref.load %extra[%elem_col632] : memref<4096xf32>
          %elem_v644 = arith.addf %elem_v642, %elem_w643 : f32
          %qdelta13 = arith.subf %elem_v644, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %elem_w645 = memref.load %gemm[%qindex14] : memref<134217728xf32>
          %elem_col646 = arith.remui %qindex14, %k_channels : index
          %elem_w647 = memref.load %bias[%elem_col646] : memref<4096xf32>
          %elem_v648 = arith.addf %elem_w645, %elem_w647 : f32
          %elem_neg649 = arith.cmpf ogt, %f00000000, %elem_v648 : f32
          %elem_m650 = arith.mulf %elem_v648, %fbf800000 : f32
          %elem_t651 = arith.select %elem_neg649, %elem_v648, %elem_m650 : f32
          %elem_s652 = math.exp %elem_t651 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d653 = arith.addf %f3f800000, %elem_s652 : f32
          %elem_num654 = arith.select %elem_neg649, %elem_s652, %f3f800000 : f32
          %elem_sg655 = arith.divf %elem_num654, %elem_d653 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v656 = arith.mulf %elem_v648, %elem_sg655 : f32
          %elem_w657 = memref.load %extra[%elem_col646] : memref<4096xf32>
          %elem_v658 = arith.addf %elem_v656, %elem_w657 : f32
          %qdelta14 = arith.subf %elem_v658, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %elem_w659 = memref.load %gemm[%qindex15] : memref<134217728xf32>
          %elem_col660 = arith.remui %qindex15, %k_channels : index
          %elem_w661 = memref.load %bias[%elem_col660] : memref<4096xf32>
          %elem_v662 = arith.addf %elem_w659, %elem_w661 : f32
          %elem_neg663 = arith.cmpf ogt, %f00000000, %elem_v662 : f32
          %elem_m664 = arith.mulf %elem_v662, %fbf800000 : f32
          %elem_t665 = arith.select %elem_neg663, %elem_v662, %elem_m664 : f32
          %elem_s666 = math.exp %elem_t665 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d667 = arith.addf %f3f800000, %elem_s666 : f32
          %elem_num668 = arith.select %elem_neg663, %elem_s666, %f3f800000 : f32
          %elem_sg669 = arith.divf %elem_num668, %elem_d667 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v670 = arith.mulf %elem_v662, %elem_sg669 : f32
          %elem_w671 = memref.load %extra[%elem_col660] : memref<4096xf32>
          %elem_v672 = arith.addf %elem_v670, %elem_w671 : f32
          %qdelta15 = arith.subf %elem_v672, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %elem_w673 = memref.load %gemm[%qindex16] : memref<134217728xf32>
          %elem_col674 = arith.remui %qindex16, %k_channels : index
          %elem_w675 = memref.load %bias[%elem_col674] : memref<4096xf32>
          %elem_v676 = arith.addf %elem_w673, %elem_w675 : f32
          %elem_neg677 = arith.cmpf ogt, %f00000000, %elem_v676 : f32
          %elem_m678 = arith.mulf %elem_v676, %fbf800000 : f32
          %elem_t679 = arith.select %elem_neg677, %elem_v676, %elem_m678 : f32
          %elem_s680 = math.exp %elem_t679 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d681 = arith.addf %f3f800000, %elem_s680 : f32
          %elem_num682 = arith.select %elem_neg677, %elem_s680, %f3f800000 : f32
          %elem_sg683 = arith.divf %elem_num682, %elem_d681 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v684 = arith.mulf %elem_v676, %elem_sg683 : f32
          %elem_w685 = memref.load %extra[%elem_col674] : memref<4096xf32>
          %elem_v686 = arith.addf %elem_v684, %elem_w685 : f32
          %qdelta16 = arith.subf %elem_v686, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %elem_w687 = memref.load %gemm[%qindex17] : memref<134217728xf32>
          %elem_col688 = arith.remui %qindex17, %k_channels : index
          %elem_w689 = memref.load %bias[%elem_col688] : memref<4096xf32>
          %elem_v690 = arith.addf %elem_w687, %elem_w689 : f32
          %elem_neg691 = arith.cmpf ogt, %f00000000, %elem_v690 : f32
          %elem_m692 = arith.mulf %elem_v690, %fbf800000 : f32
          %elem_t693 = arith.select %elem_neg691, %elem_v690, %elem_m692 : f32
          %elem_s694 = math.exp %elem_t693 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d695 = arith.addf %f3f800000, %elem_s694 : f32
          %elem_num696 = arith.select %elem_neg691, %elem_s694, %f3f800000 : f32
          %elem_sg697 = arith.divf %elem_num696, %elem_d695 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v698 = arith.mulf %elem_v690, %elem_sg697 : f32
          %elem_w699 = memref.load %extra[%elem_col688] : memref<4096xf32>
          %elem_v700 = arith.addf %elem_v698, %elem_w699 : f32
          %qdelta17 = arith.subf %elem_v700, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %elem_w701 = memref.load %gemm[%qindex18] : memref<134217728xf32>
          %elem_col702 = arith.remui %qindex18, %k_channels : index
          %elem_w703 = memref.load %bias[%elem_col702] : memref<4096xf32>
          %elem_v704 = arith.addf %elem_w701, %elem_w703 : f32
          %elem_neg705 = arith.cmpf ogt, %f00000000, %elem_v704 : f32
          %elem_m706 = arith.mulf %elem_v704, %fbf800000 : f32
          %elem_t707 = arith.select %elem_neg705, %elem_v704, %elem_m706 : f32
          %elem_s708 = math.exp %elem_t707 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d709 = arith.addf %f3f800000, %elem_s708 : f32
          %elem_num710 = arith.select %elem_neg705, %elem_s708, %f3f800000 : f32
          %elem_sg711 = arith.divf %elem_num710, %elem_d709 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v712 = arith.mulf %elem_v704, %elem_sg711 : f32
          %elem_w713 = memref.load %extra[%elem_col702] : memref<4096xf32>
          %elem_v714 = arith.addf %elem_v712, %elem_w713 : f32
          %qdelta18 = arith.subf %elem_v714, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %elem_w715 = memref.load %gemm[%qindex19] : memref<134217728xf32>
          %elem_col716 = arith.remui %qindex19, %k_channels : index
          %elem_w717 = memref.load %bias[%elem_col716] : memref<4096xf32>
          %elem_v718 = arith.addf %elem_w715, %elem_w717 : f32
          %elem_neg719 = arith.cmpf ogt, %f00000000, %elem_v718 : f32
          %elem_m720 = arith.mulf %elem_v718, %fbf800000 : f32
          %elem_t721 = arith.select %elem_neg719, %elem_v718, %elem_m720 : f32
          %elem_s722 = math.exp %elem_t721 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d723 = arith.addf %f3f800000, %elem_s722 : f32
          %elem_num724 = arith.select %elem_neg719, %elem_s722, %f3f800000 : f32
          %elem_sg725 = arith.divf %elem_num724, %elem_d723 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v726 = arith.mulf %elem_v718, %elem_sg725 : f32
          %elem_w727 = memref.load %extra[%elem_col716] : memref<4096xf32>
          %elem_v728 = arith.addf %elem_v726, %elem_w727 : f32
          %qdelta19 = arith.subf %elem_v728, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %elem_w729 = memref.load %gemm[%qindex20] : memref<134217728xf32>
          %elem_col730 = arith.remui %qindex20, %k_channels : index
          %elem_w731 = memref.load %bias[%elem_col730] : memref<4096xf32>
          %elem_v732 = arith.addf %elem_w729, %elem_w731 : f32
          %elem_neg733 = arith.cmpf ogt, %f00000000, %elem_v732 : f32
          %elem_m734 = arith.mulf %elem_v732, %fbf800000 : f32
          %elem_t735 = arith.select %elem_neg733, %elem_v732, %elem_m734 : f32
          %elem_s736 = math.exp %elem_t735 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d737 = arith.addf %f3f800000, %elem_s736 : f32
          %elem_num738 = arith.select %elem_neg733, %elem_s736, %f3f800000 : f32
          %elem_sg739 = arith.divf %elem_num738, %elem_d737 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v740 = arith.mulf %elem_v732, %elem_sg739 : f32
          %elem_w741 = memref.load %extra[%elem_col730] : memref<4096xf32>
          %elem_v742 = arith.addf %elem_v740, %elem_w741 : f32
          %qdelta20 = arith.subf %elem_v742, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %elem_w743 = memref.load %gemm[%qindex21] : memref<134217728xf32>
          %elem_col744 = arith.remui %qindex21, %k_channels : index
          %elem_w745 = memref.load %bias[%elem_col744] : memref<4096xf32>
          %elem_v746 = arith.addf %elem_w743, %elem_w745 : f32
          %elem_neg747 = arith.cmpf ogt, %f00000000, %elem_v746 : f32
          %elem_m748 = arith.mulf %elem_v746, %fbf800000 : f32
          %elem_t749 = arith.select %elem_neg747, %elem_v746, %elem_m748 : f32
          %elem_s750 = math.exp %elem_t749 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d751 = arith.addf %f3f800000, %elem_s750 : f32
          %elem_num752 = arith.select %elem_neg747, %elem_s750, %f3f800000 : f32
          %elem_sg753 = arith.divf %elem_num752, %elem_d751 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v754 = arith.mulf %elem_v746, %elem_sg753 : f32
          %elem_w755 = memref.load %extra[%elem_col744] : memref<4096xf32>
          %elem_v756 = arith.addf %elem_v754, %elem_w755 : f32
          %qdelta21 = arith.subf %elem_v756, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %elem_w757 = memref.load %gemm[%qindex22] : memref<134217728xf32>
          %elem_col758 = arith.remui %qindex22, %k_channels : index
          %elem_w759 = memref.load %bias[%elem_col758] : memref<4096xf32>
          %elem_v760 = arith.addf %elem_w757, %elem_w759 : f32
          %elem_neg761 = arith.cmpf ogt, %f00000000, %elem_v760 : f32
          %elem_m762 = arith.mulf %elem_v760, %fbf800000 : f32
          %elem_t763 = arith.select %elem_neg761, %elem_v760, %elem_m762 : f32
          %elem_s764 = math.exp %elem_t763 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d765 = arith.addf %f3f800000, %elem_s764 : f32
          %elem_num766 = arith.select %elem_neg761, %elem_s764, %f3f800000 : f32
          %elem_sg767 = arith.divf %elem_num766, %elem_d765 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v768 = arith.mulf %elem_v760, %elem_sg767 : f32
          %elem_w769 = memref.load %extra[%elem_col758] : memref<4096xf32>
          %elem_v770 = arith.addf %elem_v768, %elem_w769 : f32
          %qdelta22 = arith.subf %elem_v770, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %elem_w771 = memref.load %gemm[%qindex23] : memref<134217728xf32>
          %elem_col772 = arith.remui %qindex23, %k_channels : index
          %elem_w773 = memref.load %bias[%elem_col772] : memref<4096xf32>
          %elem_v774 = arith.addf %elem_w771, %elem_w773 : f32
          %elem_neg775 = arith.cmpf ogt, %f00000000, %elem_v774 : f32
          %elem_m776 = arith.mulf %elem_v774, %fbf800000 : f32
          %elem_t777 = arith.select %elem_neg775, %elem_v774, %elem_m776 : f32
          %elem_s778 = math.exp %elem_t777 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d779 = arith.addf %f3f800000, %elem_s778 : f32
          %elem_num780 = arith.select %elem_neg775, %elem_s778, %f3f800000 : f32
          %elem_sg781 = arith.divf %elem_num780, %elem_d779 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v782 = arith.mulf %elem_v774, %elem_sg781 : f32
          %elem_w783 = memref.load %extra[%elem_col772] : memref<4096xf32>
          %elem_v784 = arith.addf %elem_v782, %elem_w783 : f32
          %qdelta23 = arith.subf %elem_v784, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %elem_w785 = memref.load %gemm[%qindex24] : memref<134217728xf32>
          %elem_col786 = arith.remui %qindex24, %k_channels : index
          %elem_w787 = memref.load %bias[%elem_col786] : memref<4096xf32>
          %elem_v788 = arith.addf %elem_w785, %elem_w787 : f32
          %elem_neg789 = arith.cmpf ogt, %f00000000, %elem_v788 : f32
          %elem_m790 = arith.mulf %elem_v788, %fbf800000 : f32
          %elem_t791 = arith.select %elem_neg789, %elem_v788, %elem_m790 : f32
          %elem_s792 = math.exp %elem_t791 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d793 = arith.addf %f3f800000, %elem_s792 : f32
          %elem_num794 = arith.select %elem_neg789, %elem_s792, %f3f800000 : f32
          %elem_sg795 = arith.divf %elem_num794, %elem_d793 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v796 = arith.mulf %elem_v788, %elem_sg795 : f32
          %elem_w797 = memref.load %extra[%elem_col786] : memref<4096xf32>
          %elem_v798 = arith.addf %elem_v796, %elem_w797 : f32
          %qdelta24 = arith.subf %elem_v798, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %elem_w799 = memref.load %gemm[%qindex25] : memref<134217728xf32>
          %elem_col800 = arith.remui %qindex25, %k_channels : index
          %elem_w801 = memref.load %bias[%elem_col800] : memref<4096xf32>
          %elem_v802 = arith.addf %elem_w799, %elem_w801 : f32
          %elem_neg803 = arith.cmpf ogt, %f00000000, %elem_v802 : f32
          %elem_m804 = arith.mulf %elem_v802, %fbf800000 : f32
          %elem_t805 = arith.select %elem_neg803, %elem_v802, %elem_m804 : f32
          %elem_s806 = math.exp %elem_t805 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d807 = arith.addf %f3f800000, %elem_s806 : f32
          %elem_num808 = arith.select %elem_neg803, %elem_s806, %f3f800000 : f32
          %elem_sg809 = arith.divf %elem_num808, %elem_d807 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v810 = arith.mulf %elem_v802, %elem_sg809 : f32
          %elem_w811 = memref.load %extra[%elem_col800] : memref<4096xf32>
          %elem_v812 = arith.addf %elem_v810, %elem_w811 : f32
          %qdelta25 = arith.subf %elem_v812, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %elem_w813 = memref.load %gemm[%qindex26] : memref<134217728xf32>
          %elem_col814 = arith.remui %qindex26, %k_channels : index
          %elem_w815 = memref.load %bias[%elem_col814] : memref<4096xf32>
          %elem_v816 = arith.addf %elem_w813, %elem_w815 : f32
          %elem_neg817 = arith.cmpf ogt, %f00000000, %elem_v816 : f32
          %elem_m818 = arith.mulf %elem_v816, %fbf800000 : f32
          %elem_t819 = arith.select %elem_neg817, %elem_v816, %elem_m818 : f32
          %elem_s820 = math.exp %elem_t819 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d821 = arith.addf %f3f800000, %elem_s820 : f32
          %elem_num822 = arith.select %elem_neg817, %elem_s820, %f3f800000 : f32
          %elem_sg823 = arith.divf %elem_num822, %elem_d821 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v824 = arith.mulf %elem_v816, %elem_sg823 : f32
          %elem_w825 = memref.load %extra[%elem_col814] : memref<4096xf32>
          %elem_v826 = arith.addf %elem_v824, %elem_w825 : f32
          %qdelta26 = arith.subf %elem_v826, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %elem_w827 = memref.load %gemm[%qindex27] : memref<134217728xf32>
          %elem_col828 = arith.remui %qindex27, %k_channels : index
          %elem_w829 = memref.load %bias[%elem_col828] : memref<4096xf32>
          %elem_v830 = arith.addf %elem_w827, %elem_w829 : f32
          %elem_neg831 = arith.cmpf ogt, %f00000000, %elem_v830 : f32
          %elem_m832 = arith.mulf %elem_v830, %fbf800000 : f32
          %elem_t833 = arith.select %elem_neg831, %elem_v830, %elem_m832 : f32
          %elem_s834 = math.exp %elem_t833 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d835 = arith.addf %f3f800000, %elem_s834 : f32
          %elem_num836 = arith.select %elem_neg831, %elem_s834, %f3f800000 : f32
          %elem_sg837 = arith.divf %elem_num836, %elem_d835 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v838 = arith.mulf %elem_v830, %elem_sg837 : f32
          %elem_w839 = memref.load %extra[%elem_col828] : memref<4096xf32>
          %elem_v840 = arith.addf %elem_v838, %elem_w839 : f32
          %qdelta27 = arith.subf %elem_v840, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %elem_w841 = memref.load %gemm[%qindex28] : memref<134217728xf32>
          %elem_col842 = arith.remui %qindex28, %k_channels : index
          %elem_w843 = memref.load %bias[%elem_col842] : memref<4096xf32>
          %elem_v844 = arith.addf %elem_w841, %elem_w843 : f32
          %elem_neg845 = arith.cmpf ogt, %f00000000, %elem_v844 : f32
          %elem_m846 = arith.mulf %elem_v844, %fbf800000 : f32
          %elem_t847 = arith.select %elem_neg845, %elem_v844, %elem_m846 : f32
          %elem_s848 = math.exp %elem_t847 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d849 = arith.addf %f3f800000, %elem_s848 : f32
          %elem_num850 = arith.select %elem_neg845, %elem_s848, %f3f800000 : f32
          %elem_sg851 = arith.divf %elem_num850, %elem_d849 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v852 = arith.mulf %elem_v844, %elem_sg851 : f32
          %elem_w853 = memref.load %extra[%elem_col842] : memref<4096xf32>
          %elem_v854 = arith.addf %elem_v852, %elem_w853 : f32
          %qdelta28 = arith.subf %elem_v854, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %elem_w855 = memref.load %gemm[%qindex29] : memref<134217728xf32>
          %elem_col856 = arith.remui %qindex29, %k_channels : index
          %elem_w857 = memref.load %bias[%elem_col856] : memref<4096xf32>
          %elem_v858 = arith.addf %elem_w855, %elem_w857 : f32
          %elem_neg859 = arith.cmpf ogt, %f00000000, %elem_v858 : f32
          %elem_m860 = arith.mulf %elem_v858, %fbf800000 : f32
          %elem_t861 = arith.select %elem_neg859, %elem_v858, %elem_m860 : f32
          %elem_s862 = math.exp %elem_t861 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d863 = arith.addf %f3f800000, %elem_s862 : f32
          %elem_num864 = arith.select %elem_neg859, %elem_s862, %f3f800000 : f32
          %elem_sg865 = arith.divf %elem_num864, %elem_d863 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v866 = arith.mulf %elem_v858, %elem_sg865 : f32
          %elem_w867 = memref.load %extra[%elem_col856] : memref<4096xf32>
          %elem_v868 = arith.addf %elem_v866, %elem_w867 : f32
          %qdelta29 = arith.subf %elem_v868, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %elem_w869 = memref.load %gemm[%qindex30] : memref<134217728xf32>
          %elem_col870 = arith.remui %qindex30, %k_channels : index
          %elem_w871 = memref.load %bias[%elem_col870] : memref<4096xf32>
          %elem_v872 = arith.addf %elem_w869, %elem_w871 : f32
          %elem_neg873 = arith.cmpf ogt, %f00000000, %elem_v872 : f32
          %elem_m874 = arith.mulf %elem_v872, %fbf800000 : f32
          %elem_t875 = arith.select %elem_neg873, %elem_v872, %elem_m874 : f32
          %elem_s876 = math.exp %elem_t875 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d877 = arith.addf %f3f800000, %elem_s876 : f32
          %elem_num878 = arith.select %elem_neg873, %elem_s876, %f3f800000 : f32
          %elem_sg879 = arith.divf %elem_num878, %elem_d877 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v880 = arith.mulf %elem_v872, %elem_sg879 : f32
          %elem_w881 = memref.load %extra[%elem_col870] : memref<4096xf32>
          %elem_v882 = arith.addf %elem_v880, %elem_w881 : f32
          %qdelta30 = arith.subf %elem_v882, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %elem_w883 = memref.load %gemm[%qindex31] : memref<134217728xf32>
          %elem_col884 = arith.remui %qindex31, %k_channels : index
          %elem_w885 = memref.load %bias[%elem_col884] : memref<4096xf32>
          %elem_v886 = arith.addf %elem_w883, %elem_w885 : f32
          %elem_neg887 = arith.cmpf ogt, %f00000000, %elem_v886 : f32
          %elem_m888 = arith.mulf %elem_v886, %fbf800000 : f32
          %elem_t889 = arith.select %elem_neg887, %elem_v886, %elem_m888 : f32
          %elem_s890 = math.exp %elem_t889 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
          %elem_d891 = arith.addf %f3f800000, %elem_s890 : f32
          %elem_num892 = arith.select %elem_neg887, %elem_s890, %f3f800000 : f32
          %elem_sg893 = arith.divf %elem_num892, %elem_d891 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
          %elem_v894 = arith.mulf %elem_v886, %elem_sg893 : f32
          %elem_w895 = memref.load %extra[%elem_col884] : memref<4096xf32>
          %elem_v896 = arith.addf %elem_v894, %elem_w895 : f32
          %qdelta31 = arith.subf %elem_v896, %mean : f32
          %qsquare31 = arith.mulf %qdelta31, %qdelta31 : f32
          %qnext31 = arith.addf %qcarry31, %qsquare31 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15, %qnext16, %qnext17, %qnext18, %qnext19, %qnext20, %qnext21, %qnext22, %qnext23, %qnext24, %qnext25, %qnext26, %qnext27, %qnext28, %qnext29, %qnext30, %qnext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult16 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult17 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult18 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult19 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult20 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult21 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult22 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult23 : f32
        %sqtree0_8 = arith.addf %qresult8, %qresult24 : f32
        %sqtree0_9 = arith.addf %qresult9, %qresult25 : f32
        %sqtree0_10 = arith.addf %qresult10, %qresult26 : f32
        %sqtree0_11 = arith.addf %qresult11, %qresult27 : f32
        %sqtree0_12 = arith.addf %qresult12, %qresult28 : f32
        %sqtree0_13 = arith.addf %qresult13, %qresult29 : f32
        %sqtree0_14 = arith.addf %qresult14, %qresult30 : f32
        %sqtree0_15 = arith.addf %qresult15, %qresult31 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_8 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_9 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_10 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_11 : f32
        %sqtree1_4 = arith.addf %sqtree0_4, %sqtree0_12 : f32
        %sqtree1_5 = arith.addf %sqtree0_5, %sqtree0_13 : f32
        %sqtree1_6 = arith.addf %sqtree0_6, %sqtree0_14 : f32
        %sqtree1_7 = arith.addf %sqtree0_7, %sqtree0_15 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_4 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_5 : f32
        %sqtree2_2 = arith.addf %sqtree1_2, %sqtree1_6 : f32
        %sqtree2_3 = arith.addf %sqtree1_3, %sqtree1_7 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_2 : f32
        %sqtree3_1 = arith.addf %sqtree2_1, %sqtree2_3 : f32
        %sqtree4_0 = arith.addf %sqtree3_0, %sqtree3_1 : f32
        %variance = arith.divf %sqtree4_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %index = arith.addi %base, %column : index
        %elem_w897 = memref.load %gemm[%index] : memref<134217728xf32>
        %elem_col898 = arith.remui %index, %k_channels : index
        %elem_w899 = memref.load %bias[%elem_col898] : memref<4096xf32>
        %elem_v900 = arith.addf %elem_w897, %elem_w899 : f32
        %elem_neg901 = arith.cmpf ogt, %f00000000, %elem_v900 : f32
        %elem_m902 = arith.mulf %elem_v900, %fbf800000 : f32
        %elem_t903 = arith.select %elem_neg901, %elem_v900, %elem_m902 : f32
        %elem_s904 = math.exp %elem_t903 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %elem_d905 = arith.addf %f3f800000, %elem_s904 : f32
        %elem_num906 = arith.select %elem_neg901, %elem_s904, %f3f800000 : f32
        %elem_sg907 = arith.divf %elem_num906, %elem_d905 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %elem_v908 = arith.mulf %elem_v900, %elem_sg907 : f32
        %elem_w909 = memref.load %extra[%elem_col898] : memref<4096xf32>
        %elem_v910 = arith.addf %elem_v908, %elem_w909 : f32
        %delta = arith.subf %elem_v910, %mean : f32
        %normalized = arith.divf %delta, %root : f32
        %affine_flat = arith.addi %base, %column : index
        %affine_channel = arith.remui %affine_flat, %affine_size : index
        %weight = memref.load %gamma[%affine_channel] : memref<4096xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %shift = memref.load %beta[%affine_channel] : memref<4096xf32>
        %affine = arith.addf %scaled, %shift : f32
        memref.store %affine, %out[%index] : memref<134217728xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
