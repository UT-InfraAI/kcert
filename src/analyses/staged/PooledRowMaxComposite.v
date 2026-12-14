(** * The async-sync-proved composite for [cta.stable_row/pooled_max] (KCert #1706 Wave 4)

    One CTA of 128 threads per row for the biased AvgPool16, GELU (declared erf),
    scale, and ordered packet-tree maximum ([core/WgmmaPooledRowMax.v]).

    Shared-memory layout ([prmc_plan], 3 single-stage slots):
    - buffer 0 (2048 B): 512 pooled window values (4 disjoint 512 B bands written
      in one [NvvmSmemStoreN] per thread, zero extra barriers);
    - buffer 1 (512 B): 64 packet summaries (+ 64 unused padding words so all 128
      threads write branchlessly without [AsyncLocalIf] over SMEM);
    - buffer 2 (512 B): 64 packet NaN flags (+ 64 unused padding words).

    Synchronization: two CTA barriers ([AsyncBarrier 0], [AsyncBarrier 1]),
    matching legacy's 2 barriers exactly. *)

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

Definition prmc_workers : nat := 128.
Definition prmc_slots : nat := 3.
Definition prmc_width : nat := 8192.
Definition prmc_windows : nat := 512.
Definition prmc_packets : nat := 64.
Definition prmc_packet_width : nat := 8.

Definition prmc_neg_inf : Z := 4286578688%Z. (* 0xFF800000 = -inf *)
Definition prmc_one_f   : Z := 1065353216%Z. (* 0x3F800000 = 1.0f *)

Definition prmc_nat_z (n : nat) : Z := Z.of_N (nvvm_bin n n).

Definition prmc_sig (rows : nat) : list (string * string) :=
  let mat := ("memref<" ++ nvvm_nat (rows * prmc_width) ++ "xf32>")%string in
  let bias := "memref<8192xf32>"%string in
  let out := ("memref<" ++ nvvm_nat rows ++ "xf32>")%string in
  [("%v0"%string, mat); ("%v1"%string, bias); ("%v2"%string, out); ("%v3"%string, "index"%string)].

Definition prmc_plan : smem_plan :=
  mk_smem_plan
    [mk_smem_region 0 0 2048;
     mk_smem_region 1 2048 512;
     mk_smem_region 2 2560 512]
    3072
    4096.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition prmc_read (mat_id bias_id : nat) (mat_ty bias_ty : normalized_type)
    (elem col : nat) (arg : nat) (coord : stable_index) : M (option nat) :=
  match coord with
  | StableElement =>
      if Nat.eqb arg mat_id then v <- ssh_fload 0 mat_ty elem ;; ret (Some v) else ret None
  | StableColumn =>
      if Nat.eqb arg bias_id then v <- ssh_fload 1 bias_ty col ;; ret (Some v) else ret None
  | StableRow | StableSingleton => ret None
  end.

Definition prmc_gen_one_window (mat_id bias_id : nat) (mat_ty bias_ty : normalized_type)
    (term_prog post_prog : stable_program)
    (rowbase thread c16 zf step : nat) : M (option nat) :=
  w_off <- kidx (step * prmc_workers) ;;
  window <- ib "arith.addi" thread w_off ;;
  wcol <- ib "arith.muli" window c16 ;;
  tap <- fresh ;;
  sum_acc <- fresh ;;
  pool_sum <- fresh ;;
  rb <- region (
    col <- ib "arith.addi" wcol tap ;;
    elem <- ib "arith.addi" rowbase col ;;
    mv <- ssh_emit_stable_program (prmc_read mat_id bias_id mat_ty bias_ty elem col) None term_prog ;;
    match mv with
    | Some v =>
        nxt <- bin "arith.addf" f32t sum_acc v ;;
        ret (Some nxt)
    | None => ret None
    end
  ) ;;
  let '(mnext, body) := rb in
  match mnext with
  | Some next_sum =>
      emit (AsyncFor (async_ssa tap) "%c0"%string (async_ssa c16) "%c1"%string
                     [LaAcc sum_acc zf next_sum pool_sum f32t] body) ;;;
      ssh_emit_stable_program (fun _ _ => ret None) (Some pool_sum) post_prog
  | None => ret None
  end.

Fixpoint prmc_gen_windows (mat_id bias_id : nat) (mat_ty bias_ty : normalized_type)
    (term_prog post_prog : stable_program)
    (rowbase thread c16 zf toff64 step rem : nat)
    : M (option (list (nat * nat * nat * nat))) :=
  match rem with
  | 0 => ret (Some [])
  | S rem' =>
      mr <- prmc_gen_one_window mat_id bias_id mat_ty bias_ty term_prog post_prog
              rowbase thread c16 zf step ;;
      match mr with
      | Some rv =>
          mrest <- prmc_gen_windows mat_id bias_id mat_ty bias_ty term_prog post_prog
                     rowbase thread c16 zf toff64 (S step) rem' ;;
          match mrest with
          | Some rest => ret (Some ((rv, step * 512, 512, toff64) :: rest))
          | None => ret None
          end
      | None => ret None
      end
  end.

Definition prmc_gen (rows mat_id bias_id : nat) (term_prog post_prog : stable_program) : M bool :=
  let mat_ty := ssh_f32_memref_ty (prmc_nat_z (rows * prmc_width)) in
  let bias_ty := ssh_f32_memref_ty 8192%Z in
  let out_ty := ssh_f32_memref_ty (prmc_nat_z rows) in
  row <- gpuid "gpu.block_id" ;;
  active <- cmp ULt idx row 3 ;;
  rb <- region (
    c0 <- kidx 0 ;;
    c1 <- kidx 1 ;;
    c4 <- kidx 4 ;;
    c7 <- kidx 7 ;;
    c8 <- kidx 8 ;;
    c16 <- kidx 16 ;;
    c63 <- kidx 63 ;;
    c64 <- kidx prmc_packets ;;
    c_width <- kidx prmc_width ;;
    zf <- kf32z ;;
    onef <- ssh_kf32w prmc_one_f ;;
    neg_inf <- ssh_kf32w prmc_neg_inf ;;
    thread <- gpuid "gpu.thread_id" ;;
    rowbase <- ib "arith.muli" row c_width ;;
    toff64 <- ssh_idx_to_boff64 c4 thread ;;
    (* Phase 1: 4 pooled windows per thread, written in ONE NvvmSmemStoreN *)
    mwin <- prmc_gen_windows mat_id bias_id mat_ty bias_ty term_prog post_prog
              rowbase thread c16 zf toff64 0 4 ;;
    match mwin with
    | None => ret false
    | Some win_items =>
        ssh_smem_store_f32_batch 0 win_items ;;;
        emit (AsyncBarrier 0%N) ;;;
        (* Phase 2: 64 packet summaries of 8 windows (branchless across 128 threads) *)
        pkt <- ib "arith.andi" thread c63 ;;
        first <- ib "arith.muli" pkt c8 ;;
        first_o64 <- ssh_idx_to_boff64 c4 first ;;
        first_val <- ssh_smem_load_f32 0 2048 first_o64 ;;
        first_uno <- ssh_cmpf FloatUnordered first_val first_val ;;
        first_flag <- sel f32t first_uno onef zf ;;
        m_iv <- fresh ;;
        prev_v <- fresh ;; prev_f <- fresh ;;
        sum_v <- fresh ;; sum_f <- fresh ;;
        rb_pkt <- region (
          member <- ib "arith.addi" m_iv c1 ;;
          midx <- ib "arith.addi" first member ;;
          mo64 <- ssh_idx_to_boff64 c4 midx ;;
          mval <- ssh_smem_load_f32 0 2048 mo64 ;;
          nxt_v <- ssh_stable_combine StableMax prev_v mval ;;
          uno <- ssh_cmpf FloatUnordered mval mval ;;
          nxt_f <- sel f32t uno onef prev_f ;;
          ret (nxt_v, nxt_f)
        ) ;;
        let '((nxt_v, nxt_f), body_pkt) := rb_pkt in
        emit (AsyncFor (async_ssa m_iv) "%c0"%string (async_ssa c7) "%c1"%string
                       [LaAcc prev_v first_val nxt_v sum_v f32t;
                        LaAcc prev_f first_flag nxt_f sum_f f32t] body_pkt) ;;;
        ssh_smem_store_f32 1 512 toff64 sum_v ;;;
        ssh_smem_store_f32 2 512 toff64 sum_f ;;;
        emit (AsyncBarrier 1%N) ;;;
        (* Phase 3: lockstep 64-packet ordered merge; leader stores row result *)
        p_iv <- fresh ;;
        max_acc <- fresh ;;
        row_max <- fresh ;;
        rb_mrg <- region (
          po64 <- ssh_idx_to_boff64 c4 p_iv ;;
          sval <- ssh_smem_load_f32 1 512 po64 ;;
          sflg <- ssh_smem_load_f32 2 512 po64 ;;
          ordered <- ssh_stable_combine StableMax max_acc sval ;;
          reset <- ssh_cmpf FloatOrderedGreater sflg zf ;;
          sel f32t reset sval ordered
        ) ;;
        let '(next_max, body_mrg) := rb_mrg in
        emit (AsyncFor (async_ssa p_iv) "%c0"%string (async_ssa c64) "%c1"%string
                       [LaAcc max_acc neg_inf next_max row_max f32t] body_mrg) ;;;
        leader <- cmp Eq idx thread c0 ;;
        rb_st <- region (ssh_fstore row_max 2 out_ty row) ;;
        let '(_, body_st) := rb_st in
        emit (AsyncLocalIf (async_ssa leader) body_st) ;;;
        ret true
    end
  ) ;;
  let '(ok, body) := rb in
  emit (AsyncBranchIf (async_ssa active) body None) ;;;
  ret ok.

Definition prmc_prog_opt (rows mat_id bias_id : nat) (term_prog post_prog : stable_program)
    : option async_mlir_stmt :=
  if negb (0 <? rows) then None
  else
    let '(ok, st) := prmc_gen rows mat_id bias_id term_prog post_prog (mk_gst 4 []) in
    if ok then Some (seq_rev (g_out st)) else None.

(** [active] is always [%v5], after [row = %v4]. *)
Definition prmc_uc : list string := ["%v5"%string].

Definition prmc_gate (rows : nat) (prog : async_mlir_stmt) : bool :=
  (0 <? rows) &&
  bk_gate prmc_slots prmc_workers prmc_uc (prmc_sig rows) prmc_plan prog.

Theorem prmc_gate_one_role : forall rows prog,
  prmc_gate rows prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g prmc_slots prmc_workers) (solo (bk_trace prmc_workers bo tc prog)) /\
    thread_settled (bk_trace prmc_workers bo tc prog).
Proof.
  intros rows prog H bo tc.
  unfold prmc_gate in H. apply andb_prop in H as [_ H].
  exact (bk_gate_one_role prmc_slots prmc_workers prmc_uc (prmc_sig rows) prmc_plan prog H bo tc).
Qed.
