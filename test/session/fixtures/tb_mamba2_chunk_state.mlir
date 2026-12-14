module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%bmat: memref<262144xf32>, %x: memref<4194304xf32>, %dt: memref<65536xf32>, %dA: memref<65536xf32>, %out: memref<4194304xf32>, %bch_lim: index) {
    %c_pl = arith.constant 4096 : index
    %n_x = arith.muli %bch_lim, %c_pl : index
    %sx = memref.alloc() : memref<4194304xf32>
    func.call @scale_x(%x, %dt, %dA, %sx, %n_x) {kcert.stage = "scale_x"} : (memref<4194304xf32>, memref<65536xf32>, memref<65536xf32>, memref<4194304xf32>, index) -> ()
    func.call @chunk_contract(%sx, %bmat, %out, %bch_lim) {kcert.stage = "chunk_contract"} : (memref<4194304xf32>, memref<262144xf32>, memref<4194304xf32>, index) -> ()
    return
  }
  func.func @scale_x(%x: memref<4194304xf32>, %dt: memref<65536xf32>, %dA: memref<65536xf32>, %sx: memref<4194304xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_l = arith.constant 64 : index
    %c_lm1 = arith.constant 63 : index
    %c_p = arith.constant 64 : index
    %c_h = arith.constant 16 : index
    %c_c = arith.constant 16 : index
    %c_pl = arith.constant 4096 : index
    %c_hp = arith.constant 1024 : index
    %c_cl = arith.constant 1024 : index
    %c_hcl = arith.constant 16384 : index
    scf.for %i = %zero to %n step %one {
      %bch = arith.divui %i, %c_pl : index
      %pl = arith.remui %i, %c_pl : index
      %p = arith.divui %pl, %c_l : index
      %l = arith.remui %pl, %c_l : index
      %bc = arith.divui %bch, %c_h : index
      %h = arith.remui %bch, %c_h : index
      %b = arith.divui %bc, %c_c : index
      %c = arith.remui %bc, %c_c : index
      %dt_b = arith.muli %b, %c_hcl : index
      %dt_h = arith.muli %h, %c_cl : index
      %dt_c = arith.muli %c, %c_l : index
      %dt_bh = arith.addi %dt_b, %dt_h : index
      %dt_bhc = arith.addi %dt_bh, %dt_c : index
      %dt_idx = arith.addi %dt_bhc, %l : index
      %da_last_idx = arith.addi %dt_bhc, %c_lm1 : index
      %bcl = arith.muli %bc, %c_l : index
      %seq = arith.addi %bcl, %l : index
      %x_seq = arith.muli %seq, %c_hp : index
      %x_h = arith.muli %h, %c_p : index
      %x_sh = arith.addi %x_seq, %x_h : index
      %x_idx = arith.addi %x_sh, %p : index
      %xv = memref.load %x[%x_idx] : memref<4194304xf32>
      %dtv = memref.load %dt[%dt_idx] : memref<65536xf32>
      %dav = memref.load %dA[%dt_idx] : memref<65536xf32>
      %dal = memref.load %dA[%da_last_idx] : memref<65536xf32>
      %diff = arith.subf %dal, %dav : f32
      %dec = math.exp %diff {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %w = arith.mulf %dec, %dtv : f32
      %res = arith.mulf %xv, %w : f32
      memref.store %res, %sx[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }
  func.func @chunk_contract(%sx: memref<4194304xf32>, %bmat: memref<262144xf32>, %out: memref<4194304xf32>, %bch_lim: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_l = arith.constant 64 : index
    %c_n = arith.constant 64 : index
    %c_pn = arith.constant 4096 : index
    %c_pl = arith.constant 4096 : index
    %c_h = arith.constant 16 : index
    %c_ln = arith.constant 4096 : index
    %init = arith.constant 0.0 : f32
    scf.for %bch = %zero to %bch_lim step %one {
      %out_base = arith.muli %bch, %c_pn : index
      %bc = arith.divui %bch, %c_h : index
      %sx_bch = arith.muli %bch, %c_pl : index
      %b_base = arith.muli %bc, %c_ln : index
      scf.for %pn = %zero to %c_pn step %one {
        %p = arith.divui %pn, %c_n : index
        %n = arith.remui %pn, %c_n : index
        %sx_p = arith.muli %p, %c_l : index
        %sx_base = arith.addi %sx_bch, %sx_p : index
        %dot = scf.for %l = %zero to %c_l step %one iter_args(%acc = %init) -> (f32) {
          %sx_idx = arith.addi %sx_base, %l : index
          %b_l = arith.muli %l, %c_n : index
          %b_bl = arith.addi %b_base, %b_l : index
          %b_idx = arith.addi %b_bl, %n : index
          %sv = memref.load %sx[%sx_idx] : memref<4194304xf32>
          %bv = memref.load %bmat[%b_idx] : memref<262144xf32>
          %next = math.fma %sv, %bv, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_idx = arith.addi %out_base, %pn : index
        memref.store %dot, %out[%out_idx] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
