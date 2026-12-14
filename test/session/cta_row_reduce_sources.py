"""Row-reduction pipelines for `reduction.cta_row_reduce` (#1687).

`JSD`, `RMSNORM` and `SOFTMAX` are the pipelines of the TritonBench tasks `TB_jsd`,
`TB_inductor_residual_rmsnorm` and `TB_inductor_softmax_fused` (branch feat/tritonbench-eval), with their shape
constants as fields. At the task shapes `jsd()`, `rmsnorm()` and `softmax()` return the task text unchanged.
"""
from __future__ import annotations


def _fill(text, **fields):
    for key, value in fields.items():
        text = text.replace("{" + key + "}", str(value))
    return text


def contract(roles, scalars, separations):
    return {"schema": "kcert.program-contract/v1",
            "buffers": [{"argument": a, "role": r, "alignment": 4} for a, r in enumerate(roles)],
            "scalars": [{"argument": len(roles) + i, "lower": 0, "upper": u} for i, u in enumerate(scalars)],
            "separations": [list(p) for p in separations]}


def _inverse(n):
    return f"{1.0 / n:.10e}"


JSD = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%log_q: memref<{N}xf32>, %log_p: memref<{N}xf32>, %out: memref<1xf32>, %groups: index, %out_one: index) {
    %row_loss = memref.alloc() : memref<{R}xf32>
    func.call @jsd_rows(%log_q, %log_p, %row_loss, %groups) {kcert.stage = "jsd_rows"} : (memref<{N}xf32>, memref<{N}xf32>, memref<{R}xf32>, index) -> ()
    func.call @jsd_mean(%row_loss, %out, %out_one) {kcert.stage = "jsd_mean"} : (memref<{R}xf32>, memref<1xf32>, index) -> ()
    return
  }
  func.func @jsd_rows(%log_q: memref<{N}xf32>, %log_p: memref<{N}xf32>, %row_loss: memref<{R}xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_cg = arith.constant {J} : index
    %c_v = arith.constant {C} : index
    %init = arith.constant 0.0 : f32
    %half = arith.constant 0.5 : f32
    scf.for %g = %zero to %groups step %one {
      %g_base = arith.muli %g, %c_cg : index
      scf.for %rg = %zero to %c_cg step %one {
        %r = arith.addi %g_base, %rg : index
        %base = arith.muli %r, %c_v : index
        %sum = scf.for %c = %zero to %c_v step %one iter_args(%acc = %init) -> (f32) {
          %idx = arith.addi %base, %c : index
          %lq = memref.load %log_q[%idx] : memref<{N}xf32>
          %lp = memref.load %log_p[%idx] : memref<{N}xf32>
          %q = math.exp %lq {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %p = math.exp %lp {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %pq = arith.addf %q, %p : f32
          %m = arith.mulf %pq, %half : f32
          %lm = math.log %m {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %dp = arith.subf %lp, %lm : f32
          %dq = arith.subf %lq, %lm : f32
          %kp = arith.mulf %p, %dp : f32
          %kq = arith.mulf %q, %dq : f32
          %ks = arith.addf %kp, %kq : f32
          %term = arith.mulf %ks, %half : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        memref.store %sum, %row_loss[%r] : memref<{R}xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
  func.func @jsd_mean(%row_loss: memref<{R}xf32>, %out: memref<1xf32>, %out_one: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_r = arith.constant {R} : index
    %init = arith.constant 0.0 : f32
    %inv_r = arith.constant {INV} : f32
    scf.for %o0 = %zero to %out_one step %one {
      scf.for %o1 = %zero to %one step %one {
        %total = scf.for %r = %zero to %c_r step %one iter_args(%acc = %init) -> (f32) {
          %v = memref.load %row_loss[%r] : memref<{R}xf32>
          %s = arith.mulf %v, %inv_r : f32
          %next = arith.addf %acc, %s : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %idx = arith.addi %o0, %o1 : index
        memref.store %total, %out[%idx] : memref<1xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
"""

RMSNORM = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<{N}xf32>, %residual: memref<{N}xf32>, %weight: memref<{C}xf32>, %out: memref<{N}xf32>, %batches: index) {
    %c_sh = arith.constant {JC} : index
    %n = arith.muli %batches, %c_sh : index
    %h = memref.alloc() : memref<{N}xf32>
    %sq = memref.alloc() : memref<{R}xf32>
    func.call @add_residual(%x, %residual, %h, %n) {kcert.stage = "add_res"} : (memref<{N}xf32>, memref<{N}xf32>, memref<{N}xf32>, index) -> ()
    func.call @row_sq_sum(%h, %sq, %batches) {kcert.stage = "sq_sum"} : (memref<{N}xf32>, memref<{R}xf32>, index) -> ()
    func.call @rms_scale(%h, %sq, %weight, %out, %n) {kcert.stage = "norm"} : (memref<{N}xf32>, memref<{R}xf32>, memref<{C}xf32>, memref<{N}xf32>, index) -> ()
    return
  }
  func.func @add_residual(%x: memref<{N}xf32>, %res: memref<{N}xf32>, %h: memref<{N}xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %n step %one {
      %xv = memref.load %x[%i] : memref<{N}xf32>
      %rv = memref.load %res[%i] : memref<{N}xf32>
      %hv = arith.addf %xv, %rv : f32
      memref.store %hv, %h[%i] : memref<{N}xf32>
    } {kcert.id = "elem"}
    return
  }
  func.func @row_sq_sum(%h: memref<{N}xf32>, %sq: memref<{R}xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_s = arith.constant {J} : index
    %c_h = arith.constant {C} : index
    %init = arith.constant 0.0 : f32
    scf.for %b = %zero to %batches step %one {
      %b_base = arith.muli %b, %c_s : index
      scf.for %s = %zero to %c_s step %one {
        %row = arith.addi %b_base, %s : index
        %base = arith.muli %row, %c_h : index
        %sum = scf.for %c = %zero to %c_h step %one iter_args(%acc = %init) -> (f32) {
          %idx = arith.addi %base, %c : index
          %v = memref.load %h[%idx] : memref<{N}xf32>
          %next = math.fma %v, %v, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        memref.store %sum, %sq[%row] : memref<{R}xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
  func.func @rms_scale(%h: memref<{N}xf32>, %sq: memref<{R}xf32>, %w: memref<{C}xf32>, %out: memref<{N}xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_h = arith.constant {C} : index
    %inv_h = arith.constant {INV} : f32
    %eps = arith.constant 1.0e-6 : f32
    %f1 = arith.constant 1.0 : f32
    scf.for %i = %zero to %n step %one {
      %r = arith.divui %i, %c_h : index
      %c = arith.remui %i, %c_h : index
      %hv = memref.load %h[%i] : memref<{N}xf32>
      %sv = memref.load %sq[%r] : memref<{R}xf32>
      %wv = memref.load %w[%c] : memref<{C}xf32>
      %mean = arith.mulf %sv, %inv_h : f32
      %ve = arith.addf %mean, %eps : f32
      %sd = math.sqrt %ve : f32
      %inv = arith.divf %f1, %sd : f32
      %nh = arith.mulf %hv, %inv : f32
      %res = arith.mulf %nh, %wv : f32
      memref.store %res, %out[%i] : memref<{N}xf32>
    } {kcert.id = "elem"}
    return
  }
}
"""

SOFTMAX = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %bias: memref<256xf32>, %out: memref<8388608xf32>, %bh_lim: index) {
    %c_ss = arith.constant 65536 : index
    %n = arith.muli %bh_lim, %c_ss : index
    %t = memref.alloc() : memref<8388608xf32>
    %m = memref.alloc() : memref<32768xf32>
    %s = memref.alloc() : memref<32768xf32>
    func.call @permute_bias(%x, %bias, %t, %n) {kcert.stage = "permute_bias"} : (memref<8388608xf32>, memref<256xf32>, memref<8388608xf32>, index) -> ()
    func.call @row_max(%t, %m, %bh_lim) {kcert.stage = "row_max"} : (memref<8388608xf32>, memref<32768xf32>, index) -> ()
    func.call @exp_sum(%t, %m, %s, %bh_lim) {kcert.stage = "exp_sum"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @normalize(%t, %m, %s, %out, %n) {kcert.stage = "normalize"} : (memref<8388608xf32>, memref<32768xf32>, memref<32768xf32>, memref<8388608xf32>, index) -> ()
    return
  }
  func.func @permute_bias(%x: memref<8388608xf32>, %bias: memref<256xf32>, %t: memref<8388608xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_s = arith.constant 256 : index
    %c_h = arith.constant 16 : index
    %c_hs = arith.constant 4096 : index
    scf.for %i = %zero to %n step %one {
      %r = arith.divui %i, %c_s : index
      %c = arith.remui %i, %c_s : index
      %b = arith.divui %r, %c_hs : index
      %hs_rem = arith.remui %r, %c_hs : index
      %h = arith.divui %hs_rem, %c_s : index
      %s = arith.remui %hs_rem, %c_s : index
      %bs = arith.muli %b, %c_s : index
      %bs_s = arith.addi %bs, %s : index
      %bsh = arith.muli %bs_s, %c_h : index
      %bsh_h = arith.addi %bsh, %h : index
      %x_base = arith.muli %bsh_h, %c_s : index
      %x_idx = arith.addi %x_base, %c : index
      %xv = memref.load %x[%x_idx] : memref<8388608xf32>
      %bv = memref.load %bias[%c] : memref<256xf32>
      %tv = arith.addf %xv, %bv : f32
      memref.store %tv, %t[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
  func.func @row_max(%t: memref<8388608xf32>, %m: memref<32768xf32>, %bh_lim: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_s = arith.constant 256 : index
    %ninf = arith.constant -3.4028234663852886e+38 : f32
    scf.for %bh = %zero to %bh_lim step %one {
      %bh_base = arith.muli %bh, %c_s : index
      scf.for %sq = %zero to %c_s step %one {
        %r = arith.addi %bh_base, %sq : index
        %base = arith.muli %r, %c_s : index
        %mx = scf.for %c = %zero to %c_s step %one iter_args(%acc = %ninf) -> (f32) {
          %idx = arith.addi %base, %c : index
          %v = memref.load %t[%idx] : memref<8388608xf32>
          %gt = arith.cmpf ogt, %v, %acc : f32
          %next = arith.select %gt, %v, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        memref.store %mx, %m[%r] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
  func.func @exp_sum(%t: memref<8388608xf32>, %m: memref<32768xf32>, %s: memref<32768xf32>, %bh_lim: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_s = arith.constant 256 : index
    %init = arith.constant 0.0 : f32
    scf.for %bh = %zero to %bh_lim step %one {
      %bh_base = arith.muli %bh, %c_s : index
      scf.for %sq = %zero to %c_s step %one {
        %r = arith.addi %bh_base, %sq : index
        %base = arith.muli %r, %c_s : index
        %mx = memref.load %m[%r] : memref<32768xf32>
        %sm = scf.for %c = %zero to %c_s step %one iter_args(%acc = %init) -> (f32) {
          %idx = arith.addi %base, %c : index
          %v = memref.load %t[%idx] : memref<8388608xf32>
          %d = arith.subf %v, %mx : f32
          %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next = arith.addf %acc, %e : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        memref.store %sm, %s[%r] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
  func.func @normalize(%t: memref<8388608xf32>, %m: memref<32768xf32>, %s: memref<32768xf32>, %out: memref<8388608xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_s = arith.constant 256 : index
    scf.for %i = %zero to %n step %one {
      %r = arith.divui %i, %c_s : index
      %v = memref.load %t[%i] : memref<8388608xf32>
      %mx = memref.load %m[%r] : memref<32768xf32>
      %sm = memref.load %s[%r] : memref<32768xf32>
      %d = arith.subf %v, %mx : f32
      %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %res = arith.divf %e, %sm : f32
      memref.store %res, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
"""


def jsd(rows=4096, columns=4096, subs=64):
    text = _fill(JSD, N=rows * columns, R=rows, C=columns, J=subs, INV=_inverse(rows))
    return text, contract(["input", "input", "output"], [rows // subs, 1], [(0, 2), (1, 2)])


def rmsnorm(batches=16, subs=1024, columns=4096, live=False):
    """`live=True` makes the residual sum `%h` a second public output."""
    rows = batches * subs
    text = _fill(RMSNORM, N=rows * columns, R=rows, C=columns, J=subs, JC=subs * columns, INV=_inverse(columns))
    if not live:
        return text, contract(["input", "input", "input", "output"], [batches], [(0, 3), (1, 3), (2, 3)])
    ty = f"memref<{rows * columns}xf32>"
    text = text.replace(f"%out: {ty}, %batches: index) {{\n    %c_sh", f"%out: {ty}, %h: {ty}, %batches: index) {{\n    %c_sh", 1)
    text = text.replace(f"    %h = memref.alloc() : {ty}\n", "", 1)
    return text, contract(["input", "input", "input", "output", "output"], [batches],
                          [(0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)])


def softmax():
    return SOFTMAX, contract(["input", "input", "output"], [128], [(0, 2), (1, 2)])
