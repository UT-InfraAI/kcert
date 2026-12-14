(** * The async-sync-proved composite for [cta.norm/groupnorm512] (KCert #1706 Wave 4)

    One CTA of 128 threads per 512-element group of the ordered two-pass
    GroupNorm + affine + Hardtanh([-2, 2]) kernel ([core/WgmmaOrderedGroupNorm512.v]).
    Every thread retains its 4 input/centered words in SSA registers between
    the two source-order 128-way reductions.

    Shared-memory layout ([gn512c_plan], 2 single-stage slots):
    - buffer 0 (512 B): 128 partial sums (one [f32] word per thread);
    - buffer 1 (512 B): 128 partial squared deviations (one [f32] word per thread).

    Synchronization: two CTA barriers ([AsyncBarrier 0], [AsyncBarrier 1]),
    cutting legacy's 4 barriers in half via lockstep 0..127 broadcast folds.

    [gn512c_gate_one_role] proves [bridge_safe /\ thread_settled] for every
    branch and trip-count oracle whenever [gn512c_gate] accepts the term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingValue
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Definition gn512c_workers : nat := 128.
Definition gn512c_slots : nat := 2.
Definition gn512c_width : nat := 512.
Definition gn512c_columns : nat := 8192.
Definition gn512c_words : Z := 8388608%Z.
Definition gn512c_cols_z : Z := 8192%Z.
Definition gn512c_words_per_thread : nat := 4.

Definition gn512c_count_word : Z := 1140850688%Z. (* 0x44000000 = 512.0f *)
Definition gn512c_eps_word   : Z := 925353388%Z.  (* 0x3727c5ac = 1e-5f *)
Definition gn512c_lower_word : Z := 3221225472%Z. (* 0xC0000000 = -2.0f *)
Definition gn512c_upper_word : Z := 1073741824%Z. (* 0x40000000 = +2.0f *)

Definition gn512c_mat_ty : normalized_type := ssh_f32_memref_ty gn512c_words.
Definition gn512c_ch_ty  : normalized_type := ssh_f32_memref_ty gn512c_cols_z.

Definition gn512c_sig : list (string * string) :=
  let mat := "memref<8388608xf32>"%string in
  let ch  := "memref<8192xf32>"%string in
  [("%v0"%string, mat); ("%v1"%string, ch); ("%v2"%string, ch);
   ("%v3"%string, ch); ("%v4"%string, mat); ("%v5"%string, "index"%string)].

Definition gn512c_plan : smem_plan :=
  mk_smem_plan
    [mk_smem_region 0 0 512;
     mk_smem_region 1 512 512]
    1024
    2048.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Fixpoint gn512c_gen_reads (base worker c_cols : nat) (step rem acc_sum : nat)
    : M (nat * list (nat * nat * nat)) :=
  match rem with
  | 0 => ret (acc_sum, [])
  | S rem' =>
      off <- kidx (step * gn512c_workers) ;;
      slot <- ib "arith.addi" worker off ;;
      ix <- ib "arith.addi" base slot ;;
      ch <- ib "arith.remui" ix c_cols ;;
      raw <- ssh_fload 0 gn512c_mat_ty ix ;;
      bv <- ssh_fload 1 gn512c_ch_ty ch ;;
      word <- bin "arith.addf" f32t raw bv ;;
      next_sum <- bin "arith.addf" f32t acc_sum word ;;
      rr <- gn512c_gen_reads base worker c_cols (S step) rem' next_sum ;;
      let '(final_sum, rest) := rr in
      ret (final_sum, (ix, ch, word) :: rest)
  end.

Fixpoint gn512c_gen_devs (mean : nat) (items : list (nat * nat * nat)) (acc_sq : nat)
    : M (nat * list (nat * nat * nat)) :=
  match items with
  | [] => ret (acc_sq, [])
  | (ix, ch, word) :: rest =>
      centered <- bin "arith.subf" f32t word mean ;;
      sq <- bin "arith.mulf" f32t centered centered ;;
      next_sq <- bin "arith.addf" f32t acc_sq sq ;;
      rd <- gn512c_gen_devs mean rest next_sq ;;
      let '(final_sq, rest_c) := rd in
      ret (final_sq, (ix, ch, centered) :: rest_c)
  end.

Fixpoint gn512c_gen_outs (denom lower_f upper_f : nat) (items : list (nat * nat * nat)) : M unit :=
  match items with
  | [] => ret tt
  | (ix, ch, centered) :: rest =>
      frac <- bin "arith.divf" f32t centered denom ;;
      gamma <- ssh_fload 2 gn512c_ch_ty ch ;;
      scaled <- bin "arith.mulf" f32t frac gamma ;;
      beta <- ssh_fload 3 gn512c_ch_ty ch ;;
      affine <- bin "arith.addf" f32t scaled beta ;;
      low <- ssh_cmpf FloatOrderedLessEqual affine lower_f ;;
      clipped <- sel f32t low lower_f affine ;;
      high <- ssh_cmpf FloatOrderedLessEqual upper_f clipped ;;
      val <- sel f32t high upper_f clipped ;;
      ssh_fstore val 4 gn512c_mat_ty ix ;;;
      gn512c_gen_outs denom lower_f upper_f rest
  end.

Definition gn512c_gen : M nat :=
  grp <- gpuid "gpu.block_id" ;;
  live <- cmp ULt idx grp 5 ;;
  rb <- region (
    c4 <- kidx 4 ;;
    c128 <- kidx gn512c_workers ;;
    c512 <- kidx gn512c_width ;;
    c_cols <- kidx gn512c_columns ;;
    zf <- kf32z ;;
    count_f <- ssh_kf32w gn512c_count_word ;;
    eps_f <- ssh_kf32w gn512c_eps_word ;;
    lower_f <- ssh_kf32w gn512c_lower_word ;;
    upper_f <- ssh_kf32w gn512c_upper_word ;;
    worker <- gpuid "gpu.thread_id" ;;
    base <- ib "arith.muli" grp c512 ;;
    woff64 <- ssh_idx_to_boff64 c4 worker ;;
    rr <- gn512c_gen_reads base worker c_cols 0 gn512c_words_per_thread zf ;;
    let '(sum_total, words) := rr in
    ssh_smem_store_f32 0 512 woff64 sum_total ;;;
    emit (AsyncBarrier 0%N) ;;;
    fold_sum <- ssh_lockstep_fold StableSum 0 512 c128 c4 zf ;;
    mean <- bin "arith.divf" f32t fold_sum count_f ;;
    rd <- gn512c_gen_devs mean words zf ;;
    let '(sq_total, centereds) := rd in
    ssh_smem_store_f32 1 512 woff64 sq_total ;;;
    emit (AsyncBarrier 1%N) ;;;
    fold_var <- ssh_lockstep_fold StableSum 1 512 c128 c4 zf ;;
    variance <- bin "arith.divf" f32t fold_var count_f ;;
    shifted <- bin "arith.addf" f32t variance eps_f ;;
    denom <- fresh ;;
    emit (AsyncNvvm (NvvmSqrtRnF denom shifted)) ;;;
    gn512c_gen_outs denom lower_f upper_f centereds
  ) ;;
  let '(_, body) := rb in
  emit (AsyncBranchIf (async_ssa live) body None) ;;;
  ret live.

Definition gn512c_prog : async_mlir_stmt :=
  let '(_, st) := gn512c_gen (mk_gst 6 []) in seq_rev (g_out st).

(** [live] is always [%v7], after [grp = %v6]. *)
Definition gn512c_uc : list string := ["%v7"%string].

Definition gn512c_gate (prog : async_mlir_stmt) : bool :=
  bk_gate gn512c_slots gn512c_workers gn512c_uc gn512c_sig gn512c_plan prog.

Theorem gn512c_gate_one_role : forall prog,
  gn512c_gate prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g gn512c_slots gn512c_workers) (solo (bk_trace gn512c_workers bo tc prog)) /\
    thread_settled (bk_trace gn512c_workers bo tc prog).
Proof.
  intros prog H bo tc.
  exact (bk_gate_one_role gn512c_slots gn512c_workers gn512c_uc gn512c_sig gn512c_plan prog H bo tc).
Qed.
