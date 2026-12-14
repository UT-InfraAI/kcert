(** * The async-sync-proved composite for [cta.norm/instance_norm] (KCert #1706 Wave 4)

    One CTA of 256 threads per row of the ordered two-pass instance
    normalization ([emit/RowNormRetentionPrinter.v], [core/OrderedInstanceNormBinding.v]).
    Every thread retains its [steps] input words and centered words in SSA
    registers between the two source-order 256-way reductions.

    Shared-memory layout ([rn_plan], 2 single-stage slots):
    - buffer 0 (1024 B): 256 partial sums (one [f32] word per thread);
    - buffer 1 (1024 B): 256 partial squared deviations (one [f32] word per thread).

    Synchronization: two CTA barriers ([AsyncBarrier 0], [AsyncBarrier 1]), one
    after each shared store; all 256 threads perform the identical 0..255
    broadcast fold in lockstep so every thread obtains the exact bitwise
    identical mean and [sqrt.rn.f32] denominator without extra broadcast slots
    or leader divergence.

    [rn_gate_one_role] proves [bridge_safe /\ thread_settled] for every branch
    and trip-count oracle whenever [rn_gate] accepts the generated term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingMode FloatingValue
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad AsyncBarrierKernel.
Import ListNotations.
Local Open Scope nat_scope.

Definition rn_workers : nat := 256.
Definition rn_slots : nat := 2.
Definition rn_eps_word : Z := 925353388%Z. (* 0x3727c5ac = 1e-5f *)

Definition rn_nat_to_Z (v : nat) : Z := Z.of_N (nvvm_bin v v).

Definition rn_count_word (steps : nat) : Z :=
  floating_compute_from_integer Binary32 NearestEven (rn_nat_to_Z (rn_workers * steps)).

Definition rn_mat_ty (rows steps : nat) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (rn_nat_to_Z (rows * (rn_workers * steps)))] NormalizedIdentity.

Definition rn_bias_ty (steps : nat) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (rn_nat_to_Z (rn_workers * steps))] NormalizedIdentity.

Definition rn_sig (rows steps : nat) : list (string * string) :=
  let mat := ("memref<" ++ nvvm_nat (rows * (rn_workers * steps)) ++ "xf32>")%string in
  let bias := ("memref<" ++ nvvm_nat (rn_workers * steps) ++ "xf32>")%string in
  [("%v0"%string, mat); ("%v1"%string, bias); ("%v2"%string, mat); ("%v3"%string, mat); ("%v4"%string, "index"%string)].

Definition rn_plan : smem_plan :=
  mk_smem_plan
    [mk_smem_region 0 0 1024;
     mk_smem_region 1 1024 1024]
    2048
    3072.

(** ** Generator helpers *)

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition kf32w (w : Z) : M nat :=
  op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral w f32t))].

Definition fload (mref : nat) (mty : normalized_type) (ix : nat) : M nat :=
  op1 "memref.load" f32t [(mref, mty); (ix, idx)] [].

Definition fstore (val mref : nat) (mty : normalized_type) (ix : nat) : M unit :=
  emit (AsyncPrim (mkp "memref.store" [(val, f32t); (mref, mty); (ix, idx)] [] [])).

Definition f32_to_i32 (x : nat) : M nat := op1 "arith.bitcast" i32t [(x, f32t)] [].
Definition i32_to_f32 (x : nat) : M nat := op1 "arith.bitcast" f32t [(x, i32t)] [].

Definition smem_store1 (buf : nat) (span : nat) (off_i64 val_f32 : nat) : M unit :=
  bits <- f32_to_i32 val_f32 ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) 0 span "" 4 None [] in
  emit (AsyncNvvm (NvvmSmemStoreN t (mk_smem_slot_ref buf 0) (bits, l) [])).

Definition smem_load1 (buf : nat) (span : nat) (off_i64 : nat) : M nat :=
  raw <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) 0 span "" 4 None [] in
  emit (AsyncNvvm (NvvmSmemLoadAt t raw (mk_smem_slot_ref buf 0) l)) ;;;
  i32_to_f32 raw.

Definition rn_fold_buf (buf c256 c4 zf : nat) : M nat :=
  iv <- fresh ;;
  acc <- fresh ;;
  out <- fresh ;;
  rb <- region (
    boff <- ib "arith.muli" iv c4 ;;
    boff64 <- icast boff i64t ;;
    w <- smem_load1 buf 1024 boff64 ;;
    bin "arith.addf" f32t acc w
  ) ;;
  let '(next_acc, body) := rb in
  emit (AsyncFor (async_ssa iv) "%c0"%string (async_ssa c256) "%c1"%string
                 [LaAcc acc zf next_acc out f32t] body) ;;;
  ret out.

Fixpoint rn_gen_reads (mat_ty bias_ty : normalized_type) (base worker zf : nat)
    (step rem : nat) (acc_sum : nat) : M (nat * list (nat * nat)) :=
  match rem with
  | 0 => ret (acc_sum, [])
  | S rem' =>
      off <- kidx (step * rn_workers) ;;
      col <- ib "arith.addi" off worker ;;
      ix <- ib "arith.addi" base col ;;
      mv <- fload 0 mat_ty ix ;;
      bv <- fload 1 bias_ty col ;;
      word <- bin "arith.addf" f32t mv bv ;;
      next_sum <- bin "arith.addf" f32t acc_sum word ;;
      rr <- rn_gen_reads mat_ty bias_ty base worker zf (S step) rem' next_sum ;;
      let '(final_sum, rest) := rr in
      ret (final_sum, (ix, word) :: rest)
  end.

Fixpoint rn_gen_devs (mean : nat) (items : list (nat * nat)) (acc_sq : nat)
    : M (nat * list (nat * nat)) :=
  match items with
  | [] => ret (acc_sq, [])
  | (ix, word) :: rest =>
      centered <- bin "arith.subf" f32t word mean ;;
      sq <- bin "arith.mulf" f32t centered centered ;;
      next_sq <- bin "arith.addf" f32t acc_sq sq ;;
      rd <- rn_gen_devs mean rest next_sq ;;
      let '(final_sq, rest_c) := rd in
      ret (final_sq, (ix, centered) :: rest_c)
  end.

Fixpoint rn_gen_outs (mat_ty : normalized_type) (denom : nat) (items : list (nat * nat)) : M unit :=
  match items with
  | [] => ret tt
  | (ix, centered) :: rest =>
      frac <- bin "arith.divf" f32t centered denom ;;
      side <- fload 2 mat_ty ix ;;
      added <- bin "arith.addf" f32t frac side ;;
      outv <- bin "arith.mulf" f32t added side ;;
      fstore outv 3 mat_ty ix ;;;
      rn_gen_outs mat_ty denom rest
  end.

Definition rn_gen (rows steps : nat) : M nat :=
  let mat_ty := rn_mat_ty rows steps in
  let bias_ty := rn_bias_ty steps in
  row <- gpuid "gpu.block_id" ;;
  live <- cmp ULt idx row 4 ;;
  rb <- region (
    c0 <- kidx 0 ;;
    c1 <- kidx 1 ;;
    c4 <- kidx 4 ;;
    c256 <- kidx rn_workers ;;
    cwidth <- kidx (rn_workers * steps) ;;
    zf <- kf32z ;;
    count_f <- kf32w (rn_count_word steps) ;;
    eps_f <- kf32w rn_eps_word ;;
    worker <- gpuid "gpu.thread_id" ;;
    base <- ib "arith.muli" row cwidth ;;
    woff <- ib "arith.muli" worker c4 ;;
    woff64 <- icast woff i64t ;;
    rr <- rn_gen_reads mat_ty bias_ty base worker zf 0 steps zf ;;
    let '(sum_total, words) := rr in
    smem_store1 0 1024 woff64 sum_total ;;;
    emit (AsyncBarrier 0%N) ;;;
    fold_sum <- rn_fold_buf 0 c256 c4 zf ;;
    mean <- bin "arith.divf" f32t fold_sum count_f ;;
    rd <- rn_gen_devs mean words zf ;;
    let '(sq_total, centereds) := rd in
    smem_store1 1 1024 woff64 sq_total ;;;
    emit (AsyncBarrier 1%N) ;;;
    fold_var <- rn_fold_buf 1 c256 c4 zf ;;
    variance <- bin "arith.divf" f32t fold_var count_f ;;
    shifted <- bin "arith.addf" f32t variance eps_f ;;
    denom <- fresh ;;
    emit (AsyncNvvm (NvvmSqrtRnF denom shifted)) ;;;
    rn_gen_outs mat_ty denom centereds
  ) ;;
  let '(_, body) := rb in
  emit (AsyncBranchIf (async_ssa live) body None) ;;;
  ret live.

Definition rn_prog (rows steps : nat) : async_mlir_stmt :=
  let '(_, st) := rn_gen rows steps (mk_gst 5 []) in seq_rev (g_out st).

(** [live] is always the second fresh SSA id ([%v6], after [row = %v5]). *)
Definition rn_uc : list string := ["%v6"%string].

Definition rn_gate (rows steps : nat) (prog : async_mlir_stmt) : bool :=
  (0 <? steps) &&
  bk_gate rn_slots rn_workers rn_uc (rn_sig rows steps) rn_plan prog.

Theorem rn_gate_one_role : forall rows steps prog,
  rn_gate rows steps prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g rn_slots rn_workers) (solo (bk_trace rn_workers bo tc prog)) /\
    thread_settled (bk_trace rn_workers bo tc prog).
Proof.
  intros rows steps prog H bo tc.
  unfold rn_gate in H. apply andb_prop in H as [_ H].
  exact (bk_gate_one_role rn_slots rn_workers rn_uc (rn_sig rows steps) rn_plan prog H bo tc).
Qed.
