(** * Proved LLM Training Backward & Fused AdamW MLIR Printer

    Emits verified [gpu.module] MLIR targeting A100 ([sm_80]) and Hopper
    ([sm_90a]) for five core LLM training kernels:
    1. [TrainRmsnormBwd]: [rmsnorm_bwd(x, weight, dy, rstd, dx, dweight)]
    2. [TrainLayernormBwd]: [layernorm_bwd(x, weight, dy, mean, rstd, dx, dweight, dbias)]
    3. [TrainCrossEntropyBwd]: [cross_entropy_bwd(logits, targets, dlogits)]
    4. [TrainFlashAttnBwd]: [flash_attn_bwd(q, k, v, o, lse, do, dq, dk, dv, scale)]
    5. [TrainFusedAdamW]: [fused_adamw(params, grads, exp_avg, exp_avg_sq,
                                       lr, beta1, beta2, eps, weight_decay, bc1, bc2)]

    Soundness certificates live in [Kcert.Core.TrainingBackwardEmission]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool
  Arith.PeanoNat Lia.
From Kcert.Analyses.training Require Import TrainingBackwardTheory.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Kernel Kind, Configuration & Validation *)

Inductive training_kernel_kind :=
| TrainRmsnormBwd
| TrainLayernormBwd
| TrainCrossEntropyBwd
| TrainFlashAttnBwd
| TrainFusedAdamW.

Definition training_kernel_kind_name (k : training_kernel_kind) : string :=
  match k with
  | TrainRmsnormBwd => "rmsnorm_bwd"
  | TrainLayernormBwd => "layernorm_bwd"
  | TrainCrossEntropyBwd => "cross_entropy_bwd"
  | TrainFlashAttnBwd => "flash_attn_bwd"
  | TrainFusedAdamW => "fused_adamw"
  end.

Definition parse_training_kernel_kind (s : string) : option training_kernel_kind :=
  if String.eqb s "rmsnorm_bwd" then Some TrainRmsnormBwd
  else if String.eqb s "layernorm_bwd" then Some TrainLayernormBwd
  else if String.eqb s "cross_entropy_bwd" then Some TrainCrossEntropyBwd
  else if String.eqb s "flash_attn_bwd" then Some TrainFlashAttnBwd
  else if String.eqb s "fused_adamw" then Some TrainFusedAdamW
  else None.

Record training_kernel_config := {
  tk_kind : training_kernel_kind;
  tk_symbol : string;
  tk_m : nat;
  tk_n : nat;
  tk_d : nat;
  tk_block_threads : nat;
}.

Definition training_kernel_dims_validb (cfg : training_kernel_config) : bool :=
  match tk_kind cfg with
  | TrainRmsnormBwd | TrainLayernormBwd | TrainCrossEntropyBwd =>
      Nat.ltb 0 (tk_m cfg) && Nat.ltb 0 (tk_n cfg)
  | TrainFlashAttnBwd =>
      Nat.ltb 0 (tk_m cfg) && Nat.ltb 0 (tk_n cfg) && Nat.ltb 0 (tk_d cfg)
  | TrainFusedAdamW =>
      Nat.ltb 0 (tk_m cfg)
  end.

Definition training_kernel_config_validb (arch : string) (cfg : training_kernel_config) : bool :=
  training_arch_supportedb arch &&
  normalized_symbol (tk_symbol cfg) &&
  training_kernel_dims_validb cfg &&
  Nat.ltb 0 (tk_block_threads cfg) &&
  Nat.leb (tk_block_threads cfg) 1024.

Definition training_kernel_grid_dims (cfg : training_kernel_config) : nat * nat * nat :=
  match tk_kind cfg with
  | TrainRmsnormBwd | TrainLayernormBwd | TrainCrossEntropyBwd =>
      (tk_m cfg, 1%nat, 1%nat)
  | TrainFlashAttnBwd =>
      (tk_n cfg, 1%nat, 1%nat)
  | TrainFusedAdamW =>
      let b := tk_block_threads cfg in
      let gx := if Nat.eqb b 0 then 0%nat else Nat.div (tk_m cfg + b - 1) b in
      (gx, 1%nat, 1%nat)
  end.

Definition training_kernel_block_dims (cfg : training_kernel_config) : nat * nat * nat :=
  (tk_block_threads cfg, 1%nat, 1%nat).

Definition training_kernel_argument_abi (k : training_kernel_kind) : list string :=
  match k with
  | TrainRmsnormBwd =>
      ["pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"]
  | TrainLayernormBwd =>
      ["pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"]
  | TrainCrossEntropyBwd =>
      ["pointer"; "pointer"; "pointer"]
  | TrainFlashAttnBwd =>
      ["pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer";
       "pointer"; "pointer"; "pointer"; "f32"]
  | TrainFusedAdamW =>
      ["pointer"; "pointer"; "pointer"; "pointer";
       "f32"; "f32"; "f32"; "f32"; "f32"; "f32"; "f32"]
  end.

(** ** 2. MLIR Emission Helpers *)

Local Definition nl := normalized_newline.

Local Definition emit_atomic_add_f32 (indent ptr_memref ty_memref idx_ssa val_ssa prefix : string)
    : string :=
  indent ++ "%" ++ prefix ++ "_bp = memref.extract_aligned_pointer_as_index " ++ ptr_memref ++ " : " ++ ty_memref ++ " -> index" ++ nl ++
  indent ++ "%" ++ prefix ++ "_bi = arith.index_cast %" ++ prefix ++ "_bp : index to i64" ++ nl ++
  indent ++ "%" ++ prefix ++ "_ii = arith.index_cast " ++ idx_ssa ++ " : index to i64" ++ nl ++
  indent ++ "%" ++ prefix ++ "_c4 = arith.constant 4 : i64" ++ nl ++
  indent ++ "%" ++ prefix ++ "_off = arith.muli %" ++ prefix ++ "_ii, %" ++ prefix ++ "_c4 : i64" ++ nl ++
  indent ++ "%" ++ prefix ++ "_addr = arith.addi %" ++ prefix ++ "_bi, %" ++ prefix ++ "_off : i64" ++ nl ++
  indent ++ "%" ++ prefix ++ "_old = llvm.inline_asm has_side_effects ""atom.global.add.f32 $0, [$1], $2;"", ""=f,l,f,~{memory}"" %" ++ prefix ++ "_addr, " ++ val_ssa ++ " : (i64, f32) -> f32" ++ nl.

Local Definition emit_exp_f32 (indent in_ssa out_ssa prefix : string) : string :=
  indent ++ "%" ++ prefix ++ "_log2e = arith.constant 1.4426950408889634 : f32" ++ nl ++
  indent ++ "%" ++ prefix ++ "_scaled = arith.mulf " ++ in_ssa ++ ", %" ++ prefix ++ "_log2e : f32" ++ nl ++
  indent ++ out_ssa ++ " = llvm.inline_asm ""ex2.approx.f32 $0, $1;"", ""=f,f"" %" ++ prefix ++ "_scaled : (f32) -> f32" ++ nl.

(** ** 3. Kernel 1: RMSNorm Backward *)

Definition print_rmsnorm_bwd_kernel (sym : string) (m n b : nat) : string :=
  let mn_s := normalized_natural (m * n)%nat in
  let m_s := normalized_natural m in
  let n_s := normalized_natural n in
  let b_s := normalized_natural b in
  let ty_mn := "memref<" ++ mn_s ++ "xf32>" in
  let ty_m := "memref<" ++ m_s ++ "xf32>" in
  let ty_n := "memref<" ++ n_s ++ "xf32>" in
  let ty_smem := "memref<" ++ b_s ++ "xf32, 3>" in
  "module attributes {gpu.container_module} {" ++ nl ++
  "  gpu.module @device {" ++ nl ++
  "    gpu.func @" ++ sym ++
  "(%x: " ++ ty_mn ++ ", %weight: " ++ ty_n ++ ", %dy: " ++ ty_mn ++
  ", %rstd: " ++ ty_m ++ ", %dx: " ++ ty_mn ++ ", %dweight: " ++ ty_n ++
  ") workgroup(%smem: " ++ ty_smem ++ ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ nl ++
  "      %row = gpu.block_id x" ++ nl ++
  "      %tid = gpu.thread_id x" ++ nl ++
  "      %c0 = arith.constant 0 : index" ++ nl ++
  "      %c1 = arith.constant 1 : index" ++ nl ++
  "      %cN = arith.constant " ++ n_s ++ " : index" ++ nl ++
  "      %cB = arith.constant " ++ b_s ++ " : index" ++ nl ++
  "      %f0 = arith.constant 0.0 : f32" ++ nl ++
  "      %n_i32 = arith.constant " ++ n_s ++ " : i32" ++ nl ++
  "      %n_f32 = arith.sitofp %n_i32 : i32 to f32" ++ nl ++
  "      %row_base = arith.muli %row, %cN : index" ++ nl ++
  "      %r = memref.load %rstd[%row] : " ++ ty_m ++ nl ++
  "      %part = scf.for %col = %tid to %cN step %cB iter_args(%acc = %f0) -> (f32) {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        %xv = memref.load %x[%idx] : " ++ ty_mn ++ nl ++
  "        %wv = memref.load %weight[%col] : " ++ ty_n ++ nl ++
  "        %dyv = memref.load %dy[%idx] : " ++ ty_mn ++ nl ++
  "        %gdy = arith.mulf %wv, %dyv : f32" ++ nl ++
  "        %prod = arith.mulf %gdy, %xv : f32" ++ nl ++
  "        %next = arith.addf %acc, %prod : f32" ++ nl ++
  "        scf.yield %next : f32" ++ nl ++
  "      }" ++ nl ++
  "      memref.store %part, %smem[%tid] : " ++ ty_smem ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %is_t0 = arith.cmpi eq, %tid, %c0 : index" ++ nl ++
  "      scf.if %is_t0 {" ++ nl ++
  "        %tot = scf.for %k = %c0 to %cB step %c1 iter_args(%s = %f0) -> (f32) {" ++ nl ++
  "          %v = memref.load %smem[%k] : " ++ ty_smem ++ nl ++
  "          %ns = arith.addf %s, %v : f32" ++ nl ++
  "          scf.yield %ns : f32" ++ nl ++
  "        }" ++ nl ++
  "        %r2 = arith.mulf %r, %r : f32" ++ nl ++
  "        %num = arith.mulf %tot, %r2 : f32" ++ nl ++
  "        %c = arith.divf %num, %n_f32 : f32" ++ nl ++
  "        memref.store %c, %smem[%c0] : " ++ ty_smem ++ nl ++
  "      }" ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %c_val = memref.load %smem[%c0] : " ++ ty_smem ++ nl ++
  "      scf.for %col = %tid to %cN step %cB {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        %xv = memref.load %x[%idx] : " ++ ty_mn ++ nl ++
  "        %wv = memref.load %weight[%col] : " ++ ty_n ++ nl ++
  "        %dyv = memref.load %dy[%idx] : " ++ ty_mn ++ nl ++
  "        %gdy = arith.mulf %wv, %dyv : f32" ++ nl ++
  "        %xc = arith.mulf %xv, %c_val : f32" ++ nl ++
  "        %diff = arith.subf %gdy, %xc : f32" ++ nl ++
  "        %dxv = arith.mulf %r, %diff : f32" ++ nl ++
  "        memref.store %dxv, %dx[%idx] : " ++ ty_mn ++ nl ++
  "        %xhat = arith.mulf %xv, %r : f32" ++ nl ++
  "        %dw = arith.mulf %dyv, %xhat : f32" ++ nl ++
  emit_atomic_add_f32 "        " "%dweight" ty_n "%col" "%dw" "dw" ++
  "      }" ++ nl ++
  "      gpu.return" ++ nl ++
  "    }" ++ nl ++
  "  }" ++ nl ++
  "}" ++ nl.

(** ** 4. Kernel 2: LayerNorm Backward *)

Definition print_layernorm_bwd_kernel (sym : string) (m n b : nat) : string :=
  let mn_s := normalized_natural (m * n)%nat in
  let m_s := normalized_natural m in
  let n_s := normalized_natural n in
  let b_s := normalized_natural b in
  let ty_mn := "memref<" ++ mn_s ++ "xf32>" in
  let ty_m := "memref<" ++ m_s ++ "xf32>" in
  let ty_n := "memref<" ++ n_s ++ "xf32>" in
  let ty_smem := "memref<" ++ b_s ++ "xf32, 3>" in
  "module attributes {gpu.container_module} {" ++ nl ++
  "  gpu.module @device {" ++ nl ++
  "    gpu.func @" ++ sym ++
  "(%x: " ++ ty_mn ++ ", %weight: " ++ ty_n ++ ", %dy: " ++ ty_mn ++
  ", %mean: " ++ ty_m ++ ", %rstd: " ++ ty_m ++
  ", %dx: " ++ ty_mn ++ ", %dweight: " ++ ty_n ++ ", %dbias: " ++ ty_n ++
  ") workgroup(%smem1: " ++ ty_smem ++ ", %smem2: " ++ ty_smem ++
  ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ nl ++
  "      %row = gpu.block_id x" ++ nl ++
  "      %tid = gpu.thread_id x" ++ nl ++
  "      %c0 = arith.constant 0 : index" ++ nl ++
  "      %c1 = arith.constant 1 : index" ++ nl ++
  "      %cN = arith.constant " ++ n_s ++ " : index" ++ nl ++
  "      %cB = arith.constant " ++ b_s ++ " : index" ++ nl ++
  "      %f0 = arith.constant 0.0 : f32" ++ nl ++
  "      %n_i32 = arith.constant " ++ n_s ++ " : i32" ++ nl ++
  "      %n_f32 = arith.sitofp %n_i32 : i32 to f32" ++ nl ++
  "      %row_base = arith.muli %row, %cN : index" ++ nl ++
  "      %mu = memref.load %mean[%row] : " ++ ty_m ++ nl ++
  "      %r = memref.load %rstd[%row] : " ++ ty_m ++ nl ++
  "      %p1, %p2 = scf.for %col = %tid to %cN step %cB iter_args(%a1 = %f0, %a2 = %f0) -> (f32, f32) {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        %xv = memref.load %x[%idx] : " ++ ty_mn ++ nl ++
  "        %wv = memref.load %weight[%col] : " ++ ty_n ++ nl ++
  "        %dyv = memref.load %dy[%idx] : " ++ ty_mn ++ nl ++
  "        %xm = arith.subf %xv, %mu : f32" ++ nl ++
  "        %xhat = arith.mulf %xm, %r : f32" ++ nl ++
  "        %gdy = arith.mulf %wv, %dyv : f32" ++ nl ++
  "        %gdy_xh = arith.mulf %gdy, %xhat : f32" ++ nl ++
  "        %na1 = arith.addf %a1, %gdy : f32" ++ nl ++
  "        %na2 = arith.addf %a2, %gdy_xh : f32" ++ nl ++
  "        scf.yield %na1, %na2 : f32, f32" ++ nl ++
  "      }" ++ nl ++
  "      memref.store %p1, %smem1[%tid] : " ++ ty_smem ++ nl ++
  "      memref.store %p2, %smem2[%tid] : " ++ ty_smem ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %is_t0 = arith.cmpi eq, %tid, %c0 : index" ++ nl ++
  "      scf.if %is_t0 {" ++ nl ++
  "        %t1, %t2 = scf.for %k = %c0 to %cB step %c1 iter_args(%s1 = %f0, %s2 = %f0) -> (f32, f32) {" ++ nl ++
  "          %v1 = memref.load %smem1[%k] : " ++ ty_smem ++ nl ++
  "          %v2 = memref.load %smem2[%k] : " ++ ty_smem ++ nl ++
  "          %ns1 = arith.addf %s1, %v1 : f32" ++ nl ++
  "          %ns2 = arith.addf %s2, %v2 : f32" ++ nl ++
  "          scf.yield %ns1, %ns2 : f32, f32" ++ nl ++
  "        }" ++ nl ++
  "        %c1_v = arith.divf %t1, %n_f32 : f32" ++ nl ++
  "        %c2_v = arith.divf %t2, %n_f32 : f32" ++ nl ++
  "        memref.store %c1_v, %smem1[%c0] : " ++ ty_smem ++ nl ++
  "        memref.store %c2_v, %smem2[%c0] : " ++ ty_smem ++ nl ++
  "      }" ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %c1_val = memref.load %smem1[%c0] : " ++ ty_smem ++ nl ++
  "      %c2_val = memref.load %smem2[%c0] : " ++ ty_smem ++ nl ++
  "      scf.for %col = %tid to %cN step %cB {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        %xv = memref.load %x[%idx] : " ++ ty_mn ++ nl ++
  "        %wv = memref.load %weight[%col] : " ++ ty_n ++ nl ++
  "        %dyv = memref.load %dy[%idx] : " ++ ty_mn ++ nl ++
  "        %xm = arith.subf %xv, %mu : f32" ++ nl ++
  "        %xhat = arith.mulf %xm, %r : f32" ++ nl ++
  "        %gdy = arith.mulf %wv, %dyv : f32" ++ nl ++
  "        %d1 = arith.subf %gdy, %c1_val : f32" ++ nl ++
  "        %xhc2 = arith.mulf %xhat, %c2_val : f32" ++ nl ++
  "        %d2 = arith.subf %d1, %xhc2 : f32" ++ nl ++
  "        %dxv = arith.mulf %r, %d2 : f32" ++ nl ++
  "        memref.store %dxv, %dx[%idx] : " ++ ty_mn ++ nl ++
  "        %dw = arith.mulf %dyv, %xhat : f32" ++ nl ++
  emit_atomic_add_f32 "        " "%dweight" ty_n "%col" "%dw" "dw" ++
  emit_atomic_add_f32 "        " "%dbias" ty_n "%col" "%dyv" "db" ++
  "      }" ++ nl ++
  "      gpu.return" ++ nl ++
  "    }" ++ nl ++
  "  }" ++ nl ++
  "}" ++ nl.

(** ** 5. Kernel 3: Cross-Entropy Backward *)

Definition print_cross_entropy_bwd_kernel (sym : string) (m v b : nat) : string :=
  let mv_s := normalized_natural (m * v)%nat in
  let m_s := normalized_natural m in
  let v_s := normalized_natural v in
  let b_s := normalized_natural b in
  let ty_mv := "memref<" ++ mv_s ++ "xf32>" in
  let ty_t := "memref<" ++ m_s ++ "xi32>" in
  let ty_smem := "memref<" ++ b_s ++ "xf32, 3>" in
  "module attributes {gpu.container_module} {" ++ nl ++
  "  gpu.module @device {" ++ nl ++
  "    gpu.func @" ++ sym ++
  "(%logits: " ++ ty_mv ++ ", %targets: " ++ ty_t ++ ", %dlogits: " ++ ty_mv ++
  ") workgroup(%smem: " ++ ty_smem ++ ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ nl ++
  "      %row = gpu.block_id x" ++ nl ++
  "      %tid = gpu.thread_id x" ++ nl ++
  "      %c0 = arith.constant 0 : index" ++ nl ++
  "      %c1 = arith.constant 1 : index" ++ nl ++
  "      %cV = arith.constant " ++ v_s ++ " : index" ++ nl ++
  "      %cB = arith.constant " ++ b_s ++ " : index" ++ nl ++
  "      %c0_i32 = arith.constant 0 : i32" ++ nl ++
  "      %cV_i32 = arith.constant " ++ v_s ++ " : i32" ++ nl ++
  "      %cM_i32 = arith.constant " ++ m_s ++ " : i32" ++ nl ++
  "      %m_f32 = arith.sitofp %cM_i32 : i32 to f32" ++ nl ++
  "      %f0 = arith.constant 0.0 : f32" ++ nl ++
  "      %f1 = arith.constant 1.0 : f32" ++ nl ++
  "      %neg_inf = arith.constant -3.4028234663852886e+38 : f32" ++ nl ++
  "      %row_base = arith.muli %row, %cV : index" ++ nl ++
  "      %tgt = memref.load %targets[%row] : " ++ ty_t ++ nl ++
  "      %ge0 = arith.cmpi sge, %tgt, %c0_i32 : i32" ++ nl ++
  "      %ltV = arith.cmpi slt, %tgt, %cV_i32 : i32" ++ nl ++
  "      %tgt_ok = arith.andi %ge0, %ltV : i1" ++ nl ++
  "      %lmax = scf.for %col = %tid to %cV step %cB iter_args(%mx = %neg_inf) -> (f32) {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        %z = memref.load %logits[%idx] : " ++ ty_mv ++ nl ++
  "        %gt = arith.cmpf ogt, %z, %mx : f32" ++ nl ++
  "        %nmx = arith.select %gt, %z, %mx : f32" ++ nl ++
  "        scf.yield %nmx : f32" ++ nl ++
  "      }" ++ nl ++
  "      memref.store %lmax, %smem[%tid] : " ++ ty_smem ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %is_t0 = arith.cmpi eq, %tid, %c0 : index" ++ nl ++
  "      scf.if %is_t0 {" ++ nl ++
  "        %rmax = scf.for %k = %c0 to %cB step %c1 iter_args(%mx = %neg_inf) -> (f32) {" ++ nl ++
  "          %v = memref.load %smem[%k] : " ++ ty_smem ++ nl ++
  "          %gt = arith.cmpf ogt, %v, %mx : f32" ++ nl ++
  "          %nmx = arith.select %gt, %v, %mx : f32" ++ nl ++
  "          scf.yield %nmx : f32" ++ nl ++
  "        }" ++ nl ++
  "        memref.store %rmax, %smem[%c0] : " ++ ty_smem ++ nl ++
  "      }" ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %row_max = memref.load %smem[%c0] : " ++ ty_smem ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %lsum = scf.for %col = %tid to %cV step %cB iter_args(%s = %f0) -> (f32) {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        %z = memref.load %logits[%idx] : " ++ ty_mv ++ nl ++
  "        %zd = arith.subf %z, %row_max : f32" ++ nl ++
  emit_exp_f32 "        " "%zd" "%ez" "ce1" ++
  "        %ns = arith.addf %s, %ez : f32" ++ nl ++
  "        scf.yield %ns : f32" ++ nl ++
  "      }" ++ nl ++
  "      memref.store %lsum, %smem[%tid] : " ++ ty_smem ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      scf.if %is_t0 {" ++ nl ++
  "        %rsum = scf.for %k = %c0 to %cB step %c1 iter_args(%s = %f0) -> (f32) {" ++ nl ++
  "          %v = memref.load %smem[%k] : " ++ ty_smem ++ nl ++
  "          %ns = arith.addf %s, %v : f32" ++ nl ++
  "          scf.yield %ns : f32" ++ nl ++
  "        }" ++ nl ++
  "        memref.store %rsum, %smem[%c0] : " ++ ty_smem ++ nl ++
  "      }" ++ nl ++
  "      gpu.barrier" ++ nl ++
  "      %row_sum = memref.load %smem[%c0] : " ++ ty_smem ++ nl ++
  "      %inv_sum = arith.divf %f1, %row_sum : f32" ++ nl ++
  "      %inv_m = arith.divf %f1, %m_f32 : f32" ++ nl ++
  "      scf.for %col = %tid to %cV step %cB {" ++ nl ++
  "        %idx = arith.addi %row_base, %col : index" ++ nl ++
  "        scf.if %tgt_ok {" ++ nl ++
  "          %z = memref.load %logits[%idx] : " ++ ty_mv ++ nl ++
  "          %zd = arith.subf %z, %row_max : f32" ++ nl ++
  emit_exp_f32 "          " "%zd" "%ez" "ce2" ++
  "          %p = arith.mulf %ez, %inv_sum : f32" ++ nl ++
  "          %col_i32 = arith.index_cast %col : index to i32" ++ nl ++
  "          %is_tgt = arith.cmpi eq, %col_i32, %tgt : i32" ++ nl ++
  "          %oh = arith.select %is_tgt, %f1, %f0 : f32" ++ nl ++
  "          %diff = arith.subf %p, %oh : f32" ++ nl ++
  "          %grad = arith.mulf %diff, %inv_m : f32" ++ nl ++
  "          memref.store %grad, %dlogits[%idx] : " ++ ty_mv ++ nl ++
  "        } else {" ++ nl ++
  "          memref.store %f0, %dlogits[%idx] : " ++ ty_mv ++ nl ++
  "        }" ++ nl ++
  "      }" ++ nl ++
  "      gpu.return" ++ nl ++
  "    }" ++ nl ++
  "  }" ++ nl ++
  "}" ++ nl.

(** ** 6. Kernel 4: FlashAttention Backward *)

Definition print_flash_attn_bwd_kernel (sym : string) (sq skv d b : nat) : string :=
  let sqd_s := normalized_natural (sq * d)%nat in
  let skvd_s := normalized_natural (skv * d)%nat in
  let sq_s := normalized_natural sq in
  let d_s := normalized_natural d in
  let b_s := normalized_natural b in
  let ty_q := "memref<" ++ sqd_s ++ "xf32>" in
  let ty_kv := "memref<" ++ skvd_s ++ "xf32>" in
  let ty_lse := "memref<" ++ sq_s ++ "xf32>" in
  let ty_smem := "memref<" ++ b_s ++ "xf32, 3>" in
  "module attributes {gpu.container_module} {" ++ nl ++
  "  gpu.module @device {" ++ nl ++
  "    gpu.func @" ++ sym ++
  "(%q: " ++ ty_q ++ ", %k: " ++ ty_kv ++ ", %v: " ++ ty_kv ++
  ", %o: " ++ ty_q ++ ", %lse: " ++ ty_lse ++ ", %do: " ++ ty_q ++
  ", %dq: " ++ ty_q ++ ", %dk: " ++ ty_kv ++ ", %dv: " ++ ty_kv ++
  ", %scale: f32" ++
  ") workgroup(%smem_s: " ++ ty_smem ++ ", %smem_dp: " ++ ty_smem ++ ", %smem_d: " ++ ty_smem ++
  ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ nl ++
  "      %j = gpu.block_id x" ++ nl ++
  "      %tid = gpu.thread_id x" ++ nl ++
  "      %c0 = arith.constant 0 : index" ++ nl ++
  "      %c1 = arith.constant 1 : index" ++ nl ++
  "      %cSq = arith.constant " ++ sq_s ++ " : index" ++ nl ++
  "      %cD = arith.constant " ++ d_s ++ " : index" ++ nl ++
  "      %cB = arith.constant " ++ b_s ++ " : index" ++ nl ++
  "      %f0 = arith.constant 0.0 : f32" ++ nl ++
  "      %j_base = arith.muli %j, %cD : index" ++ nl ++
  "      scf.for %col = %tid to %cD step %cB {" ++ nl ++
  "        %jidx = arith.addi %j_base, %col : index" ++ nl ++
  "        memref.store %f0, %dk[%jidx] : " ++ ty_kv ++ nl ++
  "        memref.store %f0, %dv[%jidx] : " ++ ty_kv ++ nl ++
  "      }" ++ nl ++
  "      %is_t0 = arith.cmpi eq, %tid, %c0 : index" ++ nl ++
  "      scf.for %i = %c0 to %cSq step %c1 {" ++ nl ++
  "        %i_base = arith.muli %i, %cD : index" ++ nl ++
  "        %ps, %pdp, %pd = scf.for %col = %tid to %cD step %cB iter_args(%as = %f0, %adp = %f0, %ad = %f0) -> (f32, f32, f32) {" ++ nl ++
  "          %iidx = arith.addi %i_base, %col : index" ++ nl ++
  "          %jidx = arith.addi %j_base, %col : index" ++ nl ++
  "          %qv = memref.load %q[%iidx] : " ++ ty_q ++ nl ++
  "          %kv = memref.load %k[%jidx] : " ++ ty_kv ++ nl ++
  "          %vv = memref.load %v[%jidx] : " ++ ty_kv ++ nl ++
  "          %ov = memref.load %o[%iidx] : " ++ ty_q ++ nl ++
  "          %dov = memref.load %do[%iidx] : " ++ ty_q ++ nl ++
  "          %qk = arith.mulf %qv, %kv : f32" ++ nl ++
  "          %dov_v = arith.mulf %dov, %vv : f32" ++ nl ++
  "          %dov_o = arith.mulf %dov, %ov : f32" ++ nl ++
  "          %nas = arith.addf %as, %qk : f32" ++ nl ++
  "          %nadp = arith.addf %adp, %dov_v : f32" ++ nl ++
  "          %nad = arith.addf %ad, %dov_o : f32" ++ nl ++
  "          scf.yield %nas, %nadp, %nad : f32, f32, f32" ++ nl ++
  "        }" ++ nl ++
  "        memref.store %ps, %smem_s[%tid] : " ++ ty_smem ++ nl ++
  "        memref.store %pdp, %smem_dp[%tid] : " ++ ty_smem ++ nl ++
  "        memref.store %pd, %smem_d[%tid] : " ++ ty_smem ++ nl ++
  "        gpu.barrier" ++ nl ++
  "        scf.if %is_t0 {" ++ nl ++
  "          %ts, %tdp, %td = scf.for %t = %c0 to %cB step %c1 iter_args(%rs = %f0, %rdp = %f0, %rd = %f0) -> (f32, f32, f32) {" ++ nl ++
  "            %vs = memref.load %smem_s[%t] : " ++ ty_smem ++ nl ++
  "            %vdp = memref.load %smem_dp[%t] : " ++ ty_smem ++ nl ++
  "            %vd = memref.load %smem_d[%t] : " ++ ty_smem ++ nl ++
  "            %nrs = arith.addf %rs, %vs : f32" ++ nl ++
  "            %nrdp = arith.addf %rdp, %vdp : f32" ++ nl ++
  "            %nrd = arith.addf %rd, %vd : f32" ++ nl ++
  "            scf.yield %nrs, %nrdp, %nrd : f32, f32, f32" ++ nl ++
  "          }" ++ nl ++
  "          %s_scaled = arith.mulf %ts, %scale : f32" ++ nl ++
  "          %lse_i = memref.load %lse[%i] : " ++ ty_lse ++ nl ++
  "          %s_sub = arith.subf %s_scaled, %lse_i : f32" ++ nl ++
  emit_exp_f32 "          " "%s_sub" "%p_ij" "fa" ++
  "          %dp_minus_d = arith.subf %tdp, %td : f32" ++ nl ++
  "          %ds_ij = arith.mulf %p_ij, %dp_minus_d : f32" ++ nl ++
  "          %ds_sc = arith.mulf %ds_ij, %scale : f32" ++ nl ++
  "          memref.store %p_ij, %smem_s[%c0] : " ++ ty_smem ++ nl ++
  "          memref.store %ds_sc, %smem_dp[%c0] : " ++ ty_smem ++ nl ++
  "        }" ++ nl ++
  "        gpu.barrier" ++ nl ++
  "        %p_val = memref.load %smem_s[%c0] : " ++ ty_smem ++ nl ++
  "        %ds_val = memref.load %smem_dp[%c0] : " ++ ty_smem ++ nl ++
  "        scf.for %col = %tid to %cD step %cB {" ++ nl ++
  "          %iidx = arith.addi %i_base, %col : index" ++ nl ++
  "          %jidx = arith.addi %j_base, %col : index" ++ nl ++
  "          %qv = memref.load %q[%iidx] : " ++ ty_q ++ nl ++
  "          %kv = memref.load %k[%jidx] : " ++ ty_kv ++ nl ++
  "          %dov = memref.load %do[%iidx] : " ++ ty_q ++ nl ++
  "          %dv_old = memref.load %dv[%jidx] : " ++ ty_kv ++ nl ++
  "          %dv_add = arith.mulf %p_val, %dov : f32" ++ nl ++
  "          %dv_new = arith.addf %dv_old, %dv_add : f32" ++ nl ++
  "          memref.store %dv_new, %dv[%jidx] : " ++ ty_kv ++ nl ++
  "          %dk_old = memref.load %dk[%jidx] : " ++ ty_kv ++ nl ++
  "          %dk_add = arith.mulf %ds_val, %qv : f32" ++ nl ++
  "          %dk_new = arith.addf %dk_old, %dk_add : f32" ++ nl ++
  "          memref.store %dk_new, %dk[%jidx] : " ++ ty_kv ++ nl ++
  "          %dq_add = arith.mulf %ds_val, %kv : f32" ++ nl ++
  emit_atomic_add_f32 "          " "%dq" ty_q "%iidx" "%dq_add" "dq" ++
  "        }" ++ nl ++
  "        gpu.barrier" ++ nl ++
  "      }" ++ nl ++
  "      gpu.return" ++ nl ++
  "    }" ++ nl ++
  "  }" ++ nl ++
  "}" ++ nl.

(** ** 7. Kernel 5: Fused AdamW Optimizer Step *)

Definition print_fused_adamw_kernel (sym : string) (n b : nat) : string :=
  let n_s := normalized_natural n in
  let b_s := normalized_natural b in
  let ty_n := "memref<" ++ n_s ++ "xf32>" in
  "module attributes {gpu.container_module} {" ++ nl ++
  "  gpu.module @device {" ++ nl ++
  "    gpu.func @" ++ sym ++
  "(%params: " ++ ty_n ++ ", %grads: " ++ ty_n ++
  ", %exp_avg: " ++ ty_n ++ ", %exp_avg_sq: " ++ ty_n ++
  ", %lr: f32, %beta1: f32, %beta2: f32, %eps: f32, %weight_decay: f32, %bc1: f32, %bc2: f32" ++
  ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ nl ++
  "      %bid = gpu.block_id x" ++ nl ++
  "      %bdim = gpu.block_dim x" ++ nl ++
  "      %tid = gpu.thread_id x" ++ nl ++
  "      %base = arith.muli %bid, %bdim : index" ++ nl ++
  "      %gid = arith.addi %base, %tid : index" ++ nl ++
  "      %cN = arith.constant " ++ n_s ++ " : index" ++ nl ++
  "      %inb = arith.cmpi ult, %gid, %cN : index" ++ nl ++
  "      scf.if %inb {" ++ nl ++
  "        %f1 = arith.constant 1.0 : f32" ++ nl ++
  "        %w = memref.load %params[%gid] : " ++ ty_n ++ nl ++
  "        %g = memref.load %grads[%gid] : " ++ ty_n ++ nl ++
  "        %m = memref.load %exp_avg[%gid] : " ++ ty_n ++ nl ++
  "        %v = memref.load %exp_avg_sq[%gid] : " ++ ty_n ++ nl ++
  "        %om1 = arith.subf %f1, %beta1 : f32" ++ nl ++
  "        %bm = arith.mulf %beta1, %m : f32" ++ nl ++
  "        %og = arith.mulf %om1, %g : f32" ++ nl ++
  "        %m_new = arith.addf %bm, %og : f32" ++ nl ++
  "        %om2 = arith.subf %f1, %beta2 : f32" ++ nl ++
  "        %bv = arith.mulf %beta2, %v : f32" ++ nl ++
  "        %g2 = arith.mulf %g, %g : f32" ++ nl ++
  "        %og2 = arith.mulf %om2, %g2 : f32" ++ nl ++
  "        %v_new = arith.addf %bv, %og2 : f32" ++ nl ++
  "        %m_hat = arith.divf %m_new, %bc1 : f32" ++ nl ++
  "        %v_hat = arith.divf %v_new, %bc2 : f32" ++ nl ++
  "        %sv = llvm.inline_asm ""sqrt.rn.f32 $0, $1;"", ""=f,f"" %v_hat : (f32) -> f32" ++ nl ++
  "        %denom = arith.addf %sv, %eps : f32" ++ nl ++
  "        %lr_wd = arith.mulf %lr, %weight_decay : f32" ++ nl ++
  "        %decay_f = arith.subf %f1, %lr_wd : f32" ++ nl ++
  "        %w_dec = arith.mulf %w, %decay_f : f32" ++ nl ++
  "        %step_ratio = arith.divf %m_hat, %denom : f32" ++ nl ++
  "        %step = arith.mulf %lr, %step_ratio : f32" ++ nl ++
  "        %w_new = arith.subf %w_dec, %step : f32" ++ nl ++
  "        memref.store %w_new, %params[%gid] : " ++ ty_n ++ nl ++
  "        memref.store %m_new, %exp_avg[%gid] : " ++ ty_n ++ nl ++
  "        memref.store %v_new, %exp_avg_sq[%gid] : " ++ ty_n ++ nl ++
  "      }" ++ nl ++
  "      gpu.return" ++ nl ++
  "    }" ++ nl ++
  "  }" ++ nl ++
  "}" ++ nl.

(** ** 8. Top-Level Checked Emitter *)

Definition emit_training_backward_kernel (arch : string) (cfg : training_kernel_config)
    : option string :=
  if negb (training_kernel_config_validb arch cfg) then None
  else
    Some (
      match tk_kind cfg with
      | TrainRmsnormBwd =>
          print_rmsnorm_bwd_kernel (tk_symbol cfg) (tk_m cfg) (tk_n cfg) (tk_block_threads cfg)
      | TrainLayernormBwd =>
          print_layernorm_bwd_kernel (tk_symbol cfg) (tk_m cfg) (tk_n cfg) (tk_block_threads cfg)
      | TrainCrossEntropyBwd =>
          print_cross_entropy_bwd_kernel (tk_symbol cfg) (tk_m cfg) (tk_n cfg) (tk_block_threads cfg)
      | TrainFlashAttnBwd =>
          print_flash_attn_bwd_kernel (tk_symbol cfg) (tk_m cfg) (tk_n cfg) (tk_d cfg) (tk_block_threads cfg)
      | TrainFusedAdamW =>
          print_fused_adamw_kernel (tk_symbol cfg) (tk_m cfg) (tk_block_threads cfg)
      end).

Lemma emit_training_backward_kernel_valid : forall arch cfg mlir,
  emit_training_backward_kernel arch cfg = Some mlir ->
  training_kernel_config_validb arch cfg = true.
Proof.
  intros arch cfg mlir Hem.
  unfold emit_training_backward_kernel in Hem.
  destruct (training_kernel_config_validb arch cfg) eqn:Hv; [reflexivity | discriminate].
Qed.

Lemma training_kernel_config_validb_arch : forall arch cfg,
  training_kernel_config_validb arch cfg = true ->
  training_arch_supportedb arch = true.
Proof.
  intros arch cfg Hv.
  unfold training_kernel_config_validb in Hv.
  rewrite !Bool.andb_true_iff in Hv. tauto.
Qed.

Lemma training_kernel_config_validb_symbol : forall arch cfg,
  training_kernel_config_validb arch cfg = true ->
  normalized_symbol (tk_symbol cfg) = true.
Proof.
  intros arch cfg Hv.
  unfold training_kernel_config_validb in Hv.
  rewrite !Bool.andb_true_iff in Hv. tauto.
Qed.

Lemma training_kernel_config_validb_threads : forall arch cfg,
  training_kernel_config_validb arch cfg = true ->
  (0 < tk_block_threads cfg <= 1024)%nat.
Proof.
  intros arch cfg Hv.
  unfold training_kernel_config_validb in Hv.
  rewrite !Bool.andb_true_iff, Nat.ltb_lt, Nat.leb_le in Hv. lia.
Qed.

Lemma training_kernel_config_validb_dims : forall arch cfg,
  training_kernel_config_validb arch cfg = true ->
  training_kernel_dims_validb cfg = true.
Proof.
  intros arch cfg Hv.
  unfold training_kernel_config_validb in Hv.
  rewrite !Bool.andb_true_iff in Hv. tauto.
Qed.
