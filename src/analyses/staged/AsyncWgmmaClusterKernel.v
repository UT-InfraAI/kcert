(** * 2-CTA Cluster Direct-RNE [wgmma] composite kernel as statements (KCert #1702 Part 2, #1706 Wave 3 Slice 4)

    Reusable statement-level composite kernel ADT and decidable gate on top of
    [ClusterDirectKnowFinal.cld_program_sound] and [ClusterLower]:
    - 2-CTA cluster ([nvvm.cluster_dim = array<i32: 2, 1, 1>]), symmetric [n_cons in {1, 2}] consumers
      (128 threads each) + 1 TMA producer (128 threads) per CTA;
    - [R >= 2] ring stages ([R = 4] or [R = 6]) with [m_full s = s], [m_empty s = R + s] per CTA;
    - Supports all 2-CTA symmetric multicast placements (row-cluster split-B wide/narrow, half-rows
      multicast-A + split-B, column-cluster split-A, and strided-reduction split-B);
    - Supports consumer-private folded bulk-store epilogues ([CkEpiBulk] -> [CldEpiBulk]) and
      multi-step consumer-private SMEM carry reduction epilogues ([CkEpiSteps] with [CkEpiCarryWrite],
      [CkEpiCarryRead], [CkEpiConsBar] -> [CldEpiCarryWrite], [CldEpiCarryRead], [CldEpiConsBar]);
    - [cldk_gate_sound]: for every branch oracle [bo], loop-count oracle [tc], tile count [T],
      and positive chunk count [C >= 1], a gate-checked 2-CTA cluster kernel is [cluster_wf],
      [cluster_safe], [cluster_phased_mc], and satisfies per-thread [ctreach] phase soundness.

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncOpConsistency AsyncPrimGuard AsyncKernelExt MbarPhaseSound PhasedRingDef
  ClusterShift ClusterLower ClusterPhaseSoundMc ClusterDirectDef ClusterDirectKnowFinal.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** 1. Pointwise Extensionality for [cluster_safe] and [cluster_phased_mc] (axiom-free) *)

Section ClusterProgsExt.
  Lemma cluster_ready_ext : forall st p1 p2 a p1',
    (forall r, p1 r = p2 r) ->
    cluster_ready st p1 a p1' ->
    exists p2', cluster_ready st p2 a p2' /\ forall r, p1' r = p2' r.
  Proof.
    intros st p1 p2 a p1' Hext Hrd.
    inversion Hrd; subst.
    - exists (set_prog p2 r rest). split.
      + eapply CReadyRole; [rewrite <- Hext; exact H | exact H0].
      + intros q. unfold set_prog. destruct (Nat.eqb q r); [reflexivity | apply Hext].
    - exists (pass_barrier p2 ps). split.
      + eapply CReadyBar; [exact H | intros r Hr; destruct (H0 r Hr) as [rest Hrest]; exists rest; rewrite <- Hext; exact Hrest].
      + intros q. unfold pass_barrier. destruct (nat_in_list q ps); [rewrite Hext; reflexivity | apply Hext].
    - exists (pass_barrier p2 ps). split.
      + eapply CReadyCluster; [exact H | intros r Hr; destruct (H0 r Hr) as [rest Hrest]; exists rest; rewrite <- Hext; exact Hrest].
      + intros q. unfold pass_barrier. destruct (nat_in_list q ps); [rewrite Hext; reflexivity | apply Hext].
    - exists p2. split; [eapply CReadyTma; eassumption | exact Hext].
  Qed.

  Lemma cluster_sched_ext : forall st0 p1 acts st p1',
    cluster_sched st0 p1 acts st p1' ->
    forall p2, (forall r, p1 r = p2 r) ->
    exists p2', cluster_sched st0 p2 acts st p2' /\ forall r, p1' r = p2' r.
  Proof.
    induction 1 as [st p | st p a st1 p1 acts st2 p2 Hrd Hst Hsc IH]; intros q Hext.
    - exists q. split; [constructor | exact Hext].
    - destruct (cluster_ready_ext _ _ _ _ _ Hext Hrd) as [q1 [Hrd' Hext1]].
      destruct (IH q1 Hext1) as [q2 [Hsc' Hext2]].
      exists q2. split; [econstructor; eassumption | exact Hext2].
  Qed.

  Lemma cluster_safe_ext : forall st0 p1 p2,
    (forall r, p1 r = p2 r) -> cluster_safe st0 p1 -> cluster_safe st0 p2.
  Proof.
    intros st0 p1 p2 Hext Hsafe acts st q a q' Hsc Hrd.
    assert (Hsym : forall r, p2 r = p1 r) by (intro r; symmetry; apply Hext).
    destruct (cluster_sched_ext _ _ _ _ _ Hsc p1 Hsym) as [p1' [Hsc1 Hext1]].
    destruct (cluster_ready_ext _ _ _ _ _ Hext1 Hrd) as [p1'' [Hrd1 _]].
    exact (Hsafe acts st p1' a p1'' Hsc1 Hrd1).
  Qed.

  Lemma cluster_know_sched_mc_ext : forall st0 ks p1 tr st p1',
    cluster_know_sched_mc st0 ks p1 tr st p1' ->
    forall p2, (forall r, p1 r = p2 r) ->
    exists p2', cluster_know_sched_mc st0 ks p2 tr st p2' /\ forall r, p1' r = p2' r.
  Proof.
    induction 1 as [st ks p | st ks p a st1 p1 tr st2 p2 Hrd Hst Hnm Hks IH]; intros q Hext.
    - exists q. split; [constructor | exact Hext].
    - destruct (cluster_ready_ext _ _ _ _ _ Hext Hrd) as [q1 [Hrd' Hext1]].
      destruct (IH q1 Hext1) as [q2 [Hks' Hext2]].
      exists q2. split; [econstructor; eassumption | exact Hext2].
  Qed.

  Lemma cluster_phased_run_mc_ext : forall st0 p1 p2 tr,
    (forall r, p1 r = p2 r) ->
    cluster_phased_run_mc st0 p1 tr ->
    cluster_phased_run_mc st0 p2 tr.
  Proof.
    intros st0 p1 p2 tr Hext [st' [p1' [Hks [Hnil Hq]]]].
    destruct (cluster_know_sched_mc_ext _ _ _ _ _ _ Hks p2 Hext) as [p2' [Hks' Hext']].
    exists st', p2'. split; [exact Hks'|]. split; [intro r; rewrite <- Hext'; apply Hnil | exact Hq].
  Qed.

  Lemma cluster_phased_mc_ext : forall st0 p1 p2,
    (forall r, p1 r = p2 r) -> cluster_phased_mc st0 p1 -> cluster_phased_mc st0 p2.
  Proof.
    intros st0 p1 p2 Hext [tr Hrun]. exists tr. exact (cluster_phased_run_mc_ext _ _ _ _ Hext Hrun).
  Qed.
End ClusterProgsExt.

(** ** 2. 2-CTA Cluster Direct-RNE Kernel ADT *)

Inductive cldk_epi_stmt : Type :=
| CkEpiSc (s : async_mlir_stmt)
| CkEpiBulk (pre : async_mlir_stmt) (store_op : nvvm_op) (slead : string) (bulk_op : nvvm_op)
            (bar_id_ssa bar_cnt_ssa : string) (post : async_mlir_stmt)
| CkEpiCarryWrite (slot_reg : nat) (pre : async_mlir_stmt) (store_op : nvvm_op) (post : async_mlir_stmt)
| CkEpiCarryRead (slot_reg : nat) (pre : async_mlir_stmt) (load_op : nvvm_op) (post : async_mlir_stmt)
| CkEpiConsBar (bar_id_ssa bar_cnt_ssa : string).

Inductive cldk_epi_plan : Type :=
| CkEpiShared (s : async_mlir_stmt)
| CkEpiFlat (items : nat -> list cldk_epi_stmt)
| CkEpiSteps (first_cond last_cond : string) (steps : nat)
             (first_items mid_items last_items : nat -> list cldk_epi_stmt).

Record cldk_tma_plan : Type := mk_cldk_tma_plan {
  ctp_local : list nvvm_op;
  ctp_mc_rank0 : option (string * nvvm_op);
  ctp_mc_both : list nvvm_op
}.

Record cldk_steps_loop : Type := mk_cldk_steps_loop {
  csl_piv : string;
  csl_civ : string;
  csl_up : string;
  csl_pg : string;
  csl_cg : string;
  csl_n : nat
}.

Record cldkernel : Type := mk_cldkernel {
  cldk_init : async_mlir_stmt;
  cldk_init_lead : string;
  cldk_init_one : string;
  cldk_init_cons : string;
  cldk_is_cons : string;
  cldk_is_c0 : string;
  cldk_prod_lead : string;
  cldk_prod_regs : nat;
  cldk_cons_regs : nat;
  cldk_ctiv : string;
  cldk_ptiv : string;
  cldk_tlo : string;
  cldk_tup : string;
  cldk_tst : string;
  cldk_ctg : string;
  cldk_cg : string;
  cldk_ptg : string;
  cldk_pg : string;
  cldk_pk : string;
  cldk_ck : string;
  cldk_chunks : string;
  cldk_ticks : string;
  cldk_prod_par : string;
  cldk_cons_par : string;
  cldk_prev_tok : string;
  cldk_last_tok : string;
  cldk_prev_rtag : string;
  cldk_last_rtag : string;
  cldk_warp_mask : string;
  cldk_warp_lead : string;
  cldk_other_rank : string;
  cldk_tx_ssa : string;
  cldk_tx_bytes : nat;
  cldk_steps : option cldk_steps_loop;
  cldk_prod_pre : async_mlir_stmt;
  cldk_prod_tile_pre : async_mlir_stmt;
  cldk_prod_chunk_pre : async_mlir_stmt;
  cldk_prod_chunk_mid : async_mlir_stmt;
  cldk_prod_tmas : cldk_tma_plan;
  cldk_prod_chunk_post : async_mlir_stmt;
  cldk_cons_pre : async_mlir_stmt;
  cldk_cons_tile_pre : async_mlir_stmt;
  cldk_cons_accs : list loop_arg;
  cldk_cons_chunk_pre : async_mlir_stmt;
  cldk_cons_chunk_iss : async_mlir_stmt;
  cldk_cons_chunk_mid : async_mlir_stmt;
  cldk_pending_cond : string;
  cldk_last_iv : string;
  cldk_last_g : string;
  cldk_cons_epi : cldk_epi_plan
}.

Section CldkStmt.
  Variables n_cons R : nat.

  Definition cldk_epi_stmt_to_async (c : nat) (it : cldk_epi_stmt) : async_mlir_stmt :=
    let bar_id := 2 + c in
    match it with
    | CkEpiSc s => s
    | CkEpiBulk pre store_op slead bulk_op bid bcnt post =>
        async_seq
          [pre;
           AsyncNvvm store_op;
           AsyncNvvm (NvvmFenceProxyAsync "cta"%string);
           AsyncNvvm (NvvmNamedBarrier bid bcnt bar_id 128);
           AsyncRoleIf slead [c] true
             (async_seq [AsyncNvvm bulk_op;
                         AsyncNvvm NvvmCpAsyncBulkCommitGroup;
                         AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 false)]) None;
           AsyncNvvm (NvvmNamedBarrier bid bcnt bar_id 128);
           post]
    | CkEpiCarryWrite _ pre store_op post =>
        async_seq [pre; AsyncNvvm store_op; post]
    | CkEpiCarryRead _ pre load_op post =>
        async_seq [pre; AsyncNvvm load_op; post]
    | CkEpiConsBar bid bcnt =>
        AsyncNvvm (NvvmNamedBarrier bid bcnt bar_id 128)
    end.

  Definition cldk_epi_list_to_async (c : nat) (its : list cldk_epi_stmt) : async_mlir_stmt :=
    async_seq (map (cldk_epi_stmt_to_async c) its).

  Definition cldk_epi_for_c (c : nat) (ep : cldk_epi_plan) : async_mlir_stmt :=
    match ep with
    | CkEpiShared s => s
    | CkEpiFlat items => cldk_epi_list_to_async c (items c)
    | CkEpiSteps fc lc _ f_its m_its l_its =>
        AsyncBranchIf fc (cldk_epi_list_to_async c (f_its c))
          (Some (AsyncBranchIf lc (cldk_epi_list_to_async c (l_its c))
                   (Some (cldk_epi_list_to_async c (m_its c)))))
    end.

  Definition cldk_epi_to_async (is_c0 : string) (ep : cldk_epi_plan) : async_mlir_stmt :=
    match ep with
    | CkEpiShared s => s
    | _ =>
        if n_cons =? 1 then cldk_epi_for_c 0 ep
        else AsyncRoleIf is_c0 [0] false (cldk_epi_for_c 0 ep) (Some (cldk_epi_for_c 1 ep))
    end.

  Definition cldk_tma_plan_to_async (tp : cldk_tma_plan) : async_mlir_stmt :=
    AsyncSeq
      (async_seq (map AsyncNvvm (ctp_local tp)))
      (AsyncSeq
         (match ctp_mc_rank0 tp with
          | Some (cond, op) => AsyncBranchIf cond (AsyncNvvm op) None
          | None => AsyncSkip
          end)
         (async_seq (map AsyncNvvm (ctp_mc_both tp)))).

  Definition cldk_mbar_inits (k : cldkernel) : async_mlir_stmt :=
    AsyncRoleIf (cldk_init_lead k) [n_cons] true
      (AsyncSeq
         (async_seq (flat_map (fun s =>
            [AsyncNvvm (NvvmMbarInit (mk_mbar_ref s) (cldk_init_one k) 1);
             AsyncNvvm (NvvmMbarInit (mk_mbar_ref (R + s)) (cldk_init_cons k) (132 * n_cons))]) (seq 0 R)))
         (AsyncNvvm NvvmFenceMbarInit))
      None.

  Definition cldk_prod_inner (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (cldk_prod_chunk_pre k)
      (AsyncSeq
         (AsyncRoleIf (cldk_prod_lead k) [n_cons] true
            (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (cldk_prod_par k) (cldk_ticks k))) None)
         (AsyncSeq (cldk_prod_chunk_mid k)
            (AsyncSeq
               (AsyncRoleIf (cldk_prod_lead k) [n_cons] true
                  (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (cldk_tx_ssa k) (cldk_tx_bytes k)))
                            (cldk_tma_plan_to_async (cldk_prod_tmas k))) None)
               (cldk_prod_chunk_post k)))).

  Definition cldk_cons_inner (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (cldk_cons_chunk_pre k)
      (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (cldk_cons_par k) (cldk_ticks k)))
         (AsyncSeq (AsyncNvvm NvvmWgmmaFenceAligned)
            (AsyncSeq (cldk_cons_chunk_iss k)
               (AsyncSeq (AsyncNvvm NvvmWgmmaCommitGroup)
                  (AsyncSeq (cldk_cons_chunk_mid k)
                     (AsyncBranchIf (cldk_pending_cond k)
                        (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 1))
                           (AsyncSeq (AsyncNvvm (NvvmMbarArriveStage (cldk_prev_tok k) (mk_mbar_ref R) (R - 1) None))
                                     (AsyncNvvm (NvvmMbarArriveRemoteWarps (cldk_prev_rtag k) (mk_mbar_ref R) (R - 1)
                                                   (cldk_warp_mask k) (cldk_warp_lead k) (cldk_other_rank k)))))
                        None)))))).

  Definition cldk_prod_tile_body (g_in : string) (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (cldk_prod_tile_pre k)
      (AsyncFor (cldk_pk k) "%c0"%string (cldk_chunks k) "%c1"%string
         [LaCounter (cldk_pg k) g_in] (cldk_prod_inner k)).

  Definition cldk_cons_tile_body (g_in : string) (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (cldk_cons_tile_pre k)
      (AsyncSeq (AsyncFor (cldk_ck k) "%c0"%string (cldk_chunks k) "%c1"%string
                   (LaCounter (cldk_cg k) g_in :: cldk_cons_accs k) (cldk_cons_inner k))
         (AsyncSeq
            (AsyncFor (cldk_last_iv k) "%c0"%string "%c1"%string "%c1"%string
               [LaCounter (cldk_last_g k) (cldk_cg k ++ "_out")%string]
               (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 0))
                  (AsyncSeq (AsyncNvvm (NvvmMbarArriveStage (cldk_last_tok k) (mk_mbar_ref R) (R - 1) None))
                            (AsyncNvvm (NvvmMbarArriveRemoteWarps (cldk_last_rtag k) (mk_mbar_ref R) (R - 1)
                                          (cldk_warp_mask k) (cldk_warp_lead k) (cldk_other_rank k))))))
            (cldk_epi_to_async (cldk_is_c0 k) (cldk_cons_epi k)))).

  Definition cldk_prod_arm (tlo tst : string) (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (cldk_prod_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "decrease"%string (cldk_prod_regs k)))
      (AsyncSeq (cldk_prod_pre k)
         (AsyncFor (cldk_ptiv k) tlo (cldk_tup k) tst [LaCounter (cldk_ptg k) "%c0"%string]
            (match cldk_steps k with
             | None => cldk_prod_tile_body (cldk_ptg k) k
             | Some sl =>
                 AsyncFor (csl_piv sl) "%c0"%string (csl_up sl) "%c1"%string
                   [LaCounter (csl_pg sl) (cldk_ptg k)]
                   (cldk_prod_tile_body (csl_pg sl) k)
             end))).

  Definition cldk_cons_arm (tlo tst : string) (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (cldk_cons_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "increase"%string (cldk_cons_regs k)))
      (AsyncSeq (cldk_cons_pre k)
         (AsyncFor (cldk_ctiv k) tlo (cldk_tup k) tst [LaCounter (cldk_ctg k) "%c0"%string]
            (match cldk_steps k with
             | None => cldk_cons_tile_body (cldk_ctg k) k
             | Some sl =>
                 AsyncFor (csl_civ sl) "%c0"%string (csl_up sl) "%c1"%string
                   [LaCounter (csl_cg sl) (cldk_ctg k)]
                   (cldk_cons_tile_body (csl_cg sl) k)
             end))).

  Definition cldk_body_with (tlo tst : string) (k : cldkernel) : async_mlir_stmt :=
    AsyncSeq (cldk_init k)
      (AsyncSeq (cldk_mbar_inits k)
         (AsyncSeq (AsyncBarrier 0%N)
            (AsyncSeq (AsyncNvvm NvvmClusterSync)
               (AsyncSeq (AsyncRoleIf (cldk_is_cons k) (seq 0 n_cons) false
                            (cldk_cons_arm tlo tst k) (Some (cldk_prod_arm tlo tst k)))
                         (AsyncNvvm NvvmClusterSync))))).

  Definition cldk_print_prog (k : cldkernel) : async_mlir_stmt := cldk_body_with (cldk_tlo k) (cldk_tst k) k.
  Definition cldk_prog (k : cldkernel) : async_mlir_stmt := cldk_body_with "%c0"%string "%c1"%string k.
End CldkStmt.

(** ** 3. Decidable Checkers, Layout, and Doubled-ID Cluster Trace Projection *)

Section CldkCheck.
  Variable rs : ring_spec.
  Variables n_cons R : nat.
  (* Local stage buffers per CTA, multicast buffers issued by CTA 0 and CTA 1,
     and optional consumer-private bulk/carry buffers. *)
  Variable local_b : list nat.
  Variable mc_b0 : list nat.          (* multicast buffers issued by CTA 0 *)
  Variable mc_b1 : list nat.          (* multicast buffers issued by CTA 1 *)
  Variable split_b : option (nat * nat). (* if [Some (b0, b1)], a [LoadOff] on [b0] writes [b0] from CTA 0 and [b1] from CTA 1 *)
  Variable bulk_b : nat -> list nat.  (* consumer c -> bulk buffer ids (depth 1) *)
  Variable carry_b : nat -> list nat. (* consumer c -> depth-1 carry buffers *)
  Variable AR : list reg_id.

  Notation base := (rs_slot_base rs).

  Definition cldk_cfg : async_check_cfg := ring_spec_cfg rs.
  Definition cldk_n_roles_cta : nat := S n_cons.
  Definition cldk_n_mbars_cta : nat := 2 * R.
  Definition cldk_n_bars_cta : nat := 2 + n_cons.

  Definition cldk_all_stage_b : list nat := local_b ++ mc_b0 ++ mc_b1.

  Definition cldk_carry_slots_of (c : nat) : list slot_id :=
    map base (carry_b c).

  Definition cldk_bulk_slots_of (c : nat) : list slot_id :=
    map base (bulk_b c).

  Definition cldk_max_slot : nat :=
    list_max
      (map (fun b => base b + R - 1) cldk_all_stage_b ++
       flat_map (fun c => cldk_bulk_slots_of c ++ cldk_carry_slots_of c) (seq 0 n_cons)).

  Definition cldk_S : nat := S cldk_max_slot.

  Definition cldk_cp : cld_params :=
    mk_cld_params
      n_cons R cldk_S
      (fun _ s => map (fun b => base b + s) local_b)
      (fun k s => map (fun b => base b + s) (if k =? 0 then mc_b0 else mc_b1))
      AR
      cldk_bulk_slots_of
      cldk_carry_slots_of.

  Definition cldk_layout : clayout := cld_layout cldk_cp.

  (** Shift a local CTA-k action to doubled-ID space. *)
  Definition cldk_sh (k : nat) (a : epoch_action) : epoch_action :=
    sh_act cldk_n_roles_cta cldk_S cldk_n_mbars_cta cldk_n_bars_cta k a.

  (** Map a multicast slot reference on CTA [k] to its local slot id (respecting [split_b]). *)
  Definition cldk_mc_slot (k : nat) (r : smem_slot_ref) (it : nat) : slot_id :=
    let b := match split_b with
             | Some (b0, b1) => if (ssr_buf r =? b0) && negb (k =? 0) then b1 else ssr_buf r
             | None => ssr_buf r
             end in
    base b + (it + ssr_stage r) mod R.

  Definition cldk_cs (mask_ssa : string) (peer_legs peer_bytes : mbar_id -> nat) : cluster_spec :=
    mk_cluster_spec rs cldk_layout mask_ssa cldk_mc_slot peer_legs peer_bytes.

  (** Slot intervals for all buffers in one CTA (for decidable disjointness). *)
  Definition cldk_buf_span (b : nat) : nat := rs_slot_depth rs b.

  Definition cldk_all_bufs : list nat :=
    cldk_all_stage_b ++
    flat_map bulk_b (seq 0 n_cons) ++
    flat_map carry_b (seq 0 n_cons).

  Definition cldk_bufs_disjb (bs : list nat) : bool :=
    nodupb bs &&
    forallb (fun a => forallb (fun b =>
      Nat.eqb a b || Nat.leb (base a + cldk_buf_span a) (base b) || Nat.leb (base b + cldk_buf_span b) (base a)) bs) bs.

  Definition cldk_lay_okb : bool :=
    (1 <=? n_cons) && (n_cons <=? 2) &&
    (2 <=? R) &&
    negb (match mc_b0 with [] => true | _ => false end) &&
    negb (match mc_b1 with [] => true | _ => false end) &&
    cldk_bufs_disjb cldk_all_bufs &&
    nat_list_eqb (rs_roles rs) (seq 0 (S n_cons)) &&
    Nat.eqb (rs_num_stages rs) R &&
    Nat.eqb (rs_mbar_depth rs) R &&
    rs_parity_phased rs &&
    negb (rs_parity_flip rs 0) && rs_parity_flip rs R &&
    forallb (fun b => Nat.eqb (rs_slot_depth rs b) R) cldk_all_stage_b &&
    forallb (fun c => forallb (fun b => Nat.eqb (rs_slot_depth rs b) 1) (bulk_b c)) (seq 0 n_cons) &&
    forallb (fun c => forallb (fun b => Nat.eqb (rs_slot_depth rs b) 1) (carry_b c)) (seq 0 n_cons) &&
    forallb (fun s => Nat.eqb (rs_tokens rs s) (length local_b + length mc_b0 + length mc_b1)) (seq 0 R).

  Definition cldk_no_ar (l : list nat) : bool :=
    forallb (fun r => negb (nat_in_list r AR)) l.

  (** Pure scalar/global/cluster-rank/acc-zero/acc-read statements (no SMEM/barrier/wgmma-issue). *)
  Fixpoint cldk_sc_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSkip | AsyncPrim _ => true
    | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
    | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
    | AsyncNvvm (NvvmGlobalVecLoad _ _ _ _ _ _ _)
    | AsyncNvvm (NvvmTmapPtr _ _)
    | AsyncNvvm (NvvmSmemDescSw128 _ _ _ _)
    | AsyncNvvm (NvvmWgmmaAccZero _ _ _)
    | AsyncNvvm (NvvmWgmmaAccRead _ _ _ _ _)
    | AsyncNvvm (NvvmShflSyncBfly _ _ _ _ _)
    | AsyncNvvm (NvvmShflSyncIdx _ _ _ _ _)
    | AsyncNvvm (NvvmHwEx2Approx _ _)
    | AsyncNvvm (NvvmHwRcpApprox _ _)
    | AsyncNvvm (NvvmHwTanhApprox _ _)
    | AsyncNvvm (NvvmHwRsqrtApprox _ _)
    | AsyncNvvm (NvvmClusterCtaRankReg _) => true
    | AsyncSeq x y => cldk_sc_okb x && cldk_sc_okb y
    | AsyncLocalIf _ x => cldk_sc_okb x
    | AsyncBranchIf _ x eo => cldk_sc_okb x && match eo with Some y => cldk_sc_okb y | None => true end
    | AsyncBranchIfV _ _ x y => cldk_sc_okb x && cldk_sc_okb y
    | AsyncFor _ _ _ _ ia b =>
        forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) ia && cldk_sc_okb b
    | _ => false
    end.

  (** Scalar statements that do NOT touch any accumulator register group in [AR]. *)
  Fixpoint cldk_scx_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSkip => true
    | AsyncPrim pr => cldk_no_ar (map fst (primitive_operands pr) ++ map fst (primitive_results pr))
    | AsyncNvvm (NvvmGlobalPtr dst mref _ _ off) => cldk_no_ar [mref; off; dst]
    | AsyncNvvm (NvvmGlobalVecStore _ vals mref _ _ ix _) => cldk_no_ar (vals ++ [mref; ix])
    | AsyncNvvm (NvvmGlobalVecLoad _ dsts mref _ _ ix _) => cldk_no_ar (dsts ++ [mref; ix])
    | AsyncNvvm (NvvmTmapPtr dst mref) => cldk_no_ar [mref; dst]
    | AsyncNvvm (NvvmSmemDescSw128 dst _ off _) => cldk_no_ar [off; dst]
    | AsyncNvvm (NvvmShflSyncBfly dst mask val off cl)
    | AsyncNvvm (NvvmShflSyncIdx dst mask val off cl) => cldk_no_ar [mask; val; off; cl; dst]
    | AsyncNvvm (NvvmHwEx2Approx dst src) | AsyncNvvm (NvvmHwRcpApprox dst src)
    | AsyncNvvm (NvvmHwTanhApprox dst src) | AsyncNvvm (NvvmHwRsqrtApprox dst src) => cldk_no_ar [src; dst]
    | AsyncNvvm (NvvmClusterCtaRankReg dst) => cldk_no_ar [dst]
    | AsyncSeq x y => cldk_scx_okb x && cldk_scx_okb y
    | AsyncLocalIf _ x => cldk_scx_okb x
    | AsyncBranchIf _ x eo => cldk_scx_okb x && match eo with Some y => cldk_scx_okb y | None => true end
    | AsyncBranchIfV _ r x y =>
        cldk_scx_okb x && cldk_scx_okb y && cldk_no_ar (map br_then r ++ map br_else r ++ map br_out r)
    | AsyncFor _ _ _ _ ia b =>
        forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) ia && cldk_scx_okb b
    | _ => false
    end.

  Definition cldk_stage_ref_okb (r : smem_slot_ref) : bool :=
    Nat.eqb (ssr_stage r) 0 && nat_in_list (ssr_buf r) cldk_all_stage_b.

  (** Consumer WGMMA issue phase: [NvvmWgmmaMmaAsync] / [NvvmWgmmaMmaAsyncDesc] on stage slots into [AR] + [cldk_scx_okb]. *)
  Fixpoint cldk_iss_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSeq x y => cldk_iss_okb x && cldk_iss_okb y
    | AsyncNvvm (NvvmWgmmaMmaAsync acc da db _ _ _ _ _ _) =>
        cldk_stage_ref_okb da && cldk_stage_ref_okb db && negb (Nat.eqb (ssr_buf da) (ssr_buf db)) &&
        nat_in_list (arr_reg_group acc) AR
    | AsyncNvvm (NvvmWgmmaMmaAsyncDesc acc da db sa sb _ _ _ _ _ _) =>
        cldk_stage_ref_okb sa && cldk_stage_ref_okb sb && negb (Nat.eqb (ssr_buf sa) (ssr_buf sb)) &&
        nat_in_list (arr_reg_group acc) AR && cldk_no_ar [da; db]
    | _ => cldk_scx_okb s
    end.

  (** Producer TMA plan checker:
      - [ctp_local] matches [local_b] in exact order (no multicast, stage 0, mbar 0);
      - [ctp_mc_rank0] + [ctp_mc_both] match [mc_b0] for CTA 0 and [mc_b1] for CTA 1 (with multicast, stage 0, mbar 0). *)
  Definition cldk_local_tma_okb (b : nat) (op : nvvm_op) : bool :=
    match op with
    | NvvmCpAsyncBulkTensorLoad r _ m _ None _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | NvvmCpAsyncBulkTensorLoadOff _ r _ _ m _ None _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | _ => false
    end.

  Definition cldk_mc_tma_okb (k b : nat) (op : nvvm_op) : bool :=
    match op with
    | NvvmCpAsyncBulkTensorLoad r _ m _ (Some _) _
    | NvvmCpAsyncBulkTensorLoadOff _ r _ _ m _ (Some _) _ =>
        let eff_b := match split_b with
                     | Some (b0, b1) => if (ssr_buf r =? b0) && negb (k =? 0) then b1 else ssr_buf r
                     | None => ssr_buf r
                     end in
        Nat.eqb eff_b b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | _ => false
    end.

  Definition cldk_tma_plan_okb (tp : cldk_tma_plan) : bool :=
    let mc0_ops := match ctp_mc_rank0 tp with Some (_, op) => op :: ctp_mc_both tp | None => ctp_mc_both tp end in
    let mc1_ops := ctp_mc_both tp in
    Nat.eqb (length (ctp_local tp)) (length local_b) &&
    forallb (fun bo => cldk_local_tma_okb (fst bo) (snd bo)) (combine local_b (ctp_local tp)) &&
    Nat.eqb (length mc0_ops) (length mc_b0) &&
    forallb (fun bo => cldk_mc_tma_okb 0 (fst bo) (snd bo)) (combine mc_b0 mc0_ops) &&
    Nat.eqb (length mc1_ops) (length mc_b1) &&
    forallb (fun bo => cldk_mc_tma_okb 1 (fst bo) (snd bo)) (combine mc_b1 mc1_ops).

  (** Epilogue item checker + clean/written abstract interpreters (decidable booleans!). *)
  Definition cldk_bulk_slot_of (c : nat) (store_op bulk_op : nvvm_op) : option slot_id :=
    match store_op, bulk_op with
    | NvvmSmemStoreN _ sr _ _, NvvmCpAsyncBulkTensorStore _ br _
    | NvvmSmemStoreVec2N _ sr _ _, NvvmCpAsyncBulkTensorStore _ br _ =>
        if Nat.eqb (ssr_buf sr) (ssr_buf br) &&
           Nat.eqb (ssr_stage sr) 0 && Nat.eqb (ssr_stage br) 0 &&
           nat_in_list (ssr_buf sr) (bulk_b c)
        then Some (base (ssr_buf sr))
        else None
    | _, _ => None
    end.

  Definition cldk_carry_write_slot_of (c slot_buf : nat) (store_op : nvvm_op) : option slot_id :=
    match store_op with
    | NvvmSmemStoreN _ sr _ _
    | NvvmSmemStoreVec4N _ sr _ _ =>
        if Nat.eqb (ssr_buf sr) slot_buf && Nat.eqb (ssr_stage sr) 0 && nat_in_list slot_buf (carry_b c)
        then Some (base slot_buf)
        else None
    | _ => None
    end.

  Definition cldk_carry_read_slot_of (c slot_buf : nat) (load_op : nvvm_op) : option slot_id :=
    match load_op with
    | NvvmSmemLoadAt _ _ sr _
    | NvvmSmemLoadVec4At _ _ _ _ _ sr _ =>
        if Nat.eqb (ssr_buf sr) slot_buf && Nat.eqb (ssr_stage sr) 0 && nat_in_list slot_buf (carry_b c)
        then Some (base slot_buf)
        else None
    | _ => None
    end.

  Definition cldk_epi_item_check (c : nat) (w cl : slot_id -> bool) (it : cldk_epi_stmt)
      : option ((slot_id -> bool) * (slot_id -> bool)) :=
    match it with
    | CkEpiSc s => if cldk_sc_okb s then Some (w, cl) else None
    | CkEpiBulk pre store_op _ bulk_op _ _ post =>
        match cldk_bulk_slot_of c store_op bulk_op with
        | Some _ => if cldk_sc_okb pre && cldk_sc_okb post then Some (w, fun _ => true) else None
        | None => None
        end
    | CkEpiCarryWrite reg pre store_op post =>
        match cldk_carry_write_slot_of c reg store_op with
        | Some s =>
            if cldk_sc_okb pre && cldk_sc_okb post && cl s
            then Some (fun x => if x =? s then true else w x,
                       fun x => if x =? s then false else cl x)
            else None
        | None => None
        end
    | CkEpiCarryRead reg pre load_op post =>
        match cldk_carry_read_slot_of c reg load_op with
        | Some s =>
            if cldk_sc_okb pre && cldk_sc_okb post && w s && cl s
            then Some (w, fun x => if x =? s then false else cl x)
            else None
        | None => None
        end
    | CkEpiConsBar _ _ => Some (w, fun _ => true)
    end.

  Fixpoint cldk_epi_list_check (c : nat) (w cl : slot_id -> bool) (its : list cldk_epi_stmt)
      : option ((slot_id -> bool) * (slot_id -> bool)) :=
    match its with
    | [] => Some (w, cl)
    | it :: rest =>
        match cldk_epi_item_check c w cl it with
        | Some (w', cl') => cldk_epi_list_check c w' cl' rest
        | None => None
        end
    end.

  Definition cldk_all_clean_on (c : nat) (cl : slot_id -> bool) : bool :=
    forallb cl (cldk_carry_slots_of c).

  Definition cldk_all_written_on (c : nat) (w : slot_id -> bool) : bool :=
    forallb w (cldk_carry_slots_of c).

  Definition cldk_epi_plan_okb (steps_opt : option cldk_steps_loop) (ep : cldk_epi_plan) : bool :=
    match steps_opt, ep with
    | None, CkEpiShared s => cldk_sc_okb s
    | None, CkEpiFlat items =>
        forallb (fun c =>
          match cldk_epi_list_check c (fun _ => false) (fun _ => true) (items c) with
          | Some (_, cl') => cldk_all_clean_on c cl'
          | None => false
          end) (seq 0 n_cons)
    | Some sl, CkEpiSteps _ _ steps f_its m_its l_its =>
        (2 <=? steps) && Nat.eqb (csl_n sl) steps &&
        forallb (fun c =>
          match cldk_epi_list_check c (fun _ => false) (fun _ => true) (f_its c) with
          | Some (w1, cl1) =>
              cldk_all_written_on c w1 && cldk_all_clean_on c cl1 &&
              match cldk_epi_list_check c w1 (fun _ => true) (m_its c),
                    cldk_epi_list_check c w1 (fun _ => true) (l_its c) with
              | Some (_, clm), Some (_, cll) => cldk_all_clean_on c clm && cldk_all_clean_on c cll
              | _, _ => false
              end
          | None => false
          end) (seq 0 n_cons)
    | _, _ => false
    end.

  Definition cldk_okb (k : cldkernel) : bool :=
    cldk_lay_okb &&
    cldk_sc_okb (cldk_init k) &&
    cldk_sc_okb (cldk_prod_pre k) &&
    cldk_sc_okb (cldk_prod_tile_pre k) &&
    cldk_sc_okb (cldk_prod_chunk_pre k) &&
    cldk_sc_okb (cldk_prod_chunk_mid k) &&
    cldk_tma_plan_okb (cldk_prod_tmas k) &&
    cldk_sc_okb (cldk_prod_chunk_post k) &&
    cldk_sc_okb (cldk_cons_pre k) &&
    cldk_sc_okb (cldk_cons_tile_pre k) &&
    cldk_scx_okb (cldk_cons_chunk_pre k) &&
    cldk_iss_okb (cldk_cons_chunk_iss k) &&
    cldk_scx_okb (cldk_cons_chunk_mid k) &&
    cldk_epi_plan_okb (cldk_steps k) (cldk_cons_epi k).

  (** ** 4. Doubled-ID 2-CTA Cluster Trace Projection *)

  Section Trace.
    Variable bo : list nat -> bool.
    Variable tc : list nat -> nat.
    Variables T C : nat.

    Definition cldk_str (k lr : nat) (el : bool) (it : nat) (p : list nat) (s : async_mlir_stmt)
        : list epoch_action :=
      map (cldk_sh k) (stmt_trace (fun _ => 128) bo tc cldk_cfg [lr] el it p s).

    Definition cldk_tma_op_trace (k : nat) (it : nat) (op : nvvm_op) : list epoch_action :=
      let pr := cld_prod cldk_cp k in
      let s := it mod R in
      match op with
      | NvvmCpAsyncBulkTensorLoad r _ _ _ None _
      | NvvmCpAsyncBulkTensorLoadOff _ r _ _ _ _ None _ =>
          [ActMbarTmaIssue pr (cld_mfull cldk_cp k s) [cld_slot cldk_cp k (base (ssr_buf r) + s)]]
      | NvvmCpAsyncBulkTensorLoad r _ _ _ (Some _) _
      | NvvmCpAsyncBulkTensorLoadOff _ r _ _ _ _ (Some _) _ =>
          let ls := cldk_mc_slot k r it in
          [ActMbarTmaIssue pr (cld_mfull cldk_cp k s) [cld_slot cldk_cp k ls];
           ActMbarTmaIssue pr (cld_mfull cldk_cp (1 - k) s) [cld_slot cldk_cp (1 - k) ls]]
      | _ => []
      end.

    Definition cldk_tma_plan_trace (k it : nat) (tp : cldk_tma_plan) : list epoch_action :=
      flat_map (cldk_tma_op_trace k it) (ctp_local tp) ++
      (match ctp_mc_rank0 tp with
       | Some (_, op) => if k =? 0 then cldk_tma_op_trace k it op else []
       | None => []
       end) ++
      flat_map (cldk_tma_op_trace k it) (ctp_mc_both tp).

    Definition cldk_epi_stmt_trace (k c : nat) (p : list nat) (it : cldk_epi_stmt)
        : list epoch_action :=
      cldk_str k c false 0 p (cldk_epi_stmt_to_async c it).

    Definition cldk_epi_list_trace (k c : nat) (p : list nat) (its : list cldk_epi_stmt)
        : list epoch_action :=
      flat_map (fun '(idx, it) => cldk_epi_stmt_trace k c (p ++ [idx]) it)
               (combine (seq 0 (length its)) its).

    Definition cldk_steps_cnt (k : cldkernel) : nat :=
      match cldk_steps k with Some sl => csl_n sl | None => 1 end.

    Definition cldk_total_tiles (k : cldkernel) : nat := T * cldk_steps_cnt k.

    Definition cldk_epi_for_tile (k c ft : nat) (kr : cldkernel) : list epoch_action :=
      match cldk_cons_epi kr with
      | CkEpiShared s => cldk_str k c false 0 [2; 8; ft] s
      | CkEpiFlat items => cldk_epi_list_trace k c [2; 8; ft] (items c)
      | CkEpiSteps _ _ steps f_its m_its l_its =>
          let s_idx := ft mod steps in
          if s_idx =? 0 then cldk_epi_list_trace k c [2; 8; ft; 0] (f_its c)
          else if S s_idx =? steps then cldk_epi_list_trace k c [2; 8; ft; 2] (l_its c)
          else cldk_epi_list_trace k c [2; 8; ft; 1] (m_its c)
      end.

    Definition cldk_prod_tile_trace (k ft : nat) (kr : cldkernel) : list epoch_action :=
      cldk_str k n_cons false (ft * C) [1; 0; ft] (cldk_prod_tile_pre kr) ++
      flat_map (fun pk =>
        let g := ft * C + pk in
        let s := g mod R in
        let pr := cld_prod cldk_cp k in
        cldk_str k n_cons false g [1; 1; ft; pk] (cldk_prod_chunk_pre kr) ++
        cldk_str k n_cons true g [1; 2; ft; pk]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (cldk_prod_par kr) (cldk_ticks kr))) ++
        cldk_str k n_cons false g [1; 3; ft; pk] (cldk_prod_chunk_mid kr) ++
        cldk_str k n_cons true g [1; 4; ft; pk]
          (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (cldk_tx_ssa kr) (cldk_tx_bytes kr))) ++
        cldk_tma_plan_trace k g (cldk_prod_tmas kr) ++
        cldk_str k n_cons false g [1; 5; ft; pk] (cldk_prod_chunk_post kr))
        (seq 0 C).

    Definition cldk_cons_tile_trace (k c ft : nat) (kr : cldkernel) : list epoch_action :=
      let r := cld_role cldk_cp k c in
      let g_end := ft * C + C in
      let s_last := (g_end + R - 1) mod R in
      cldk_str k c false (ft * C) [2; 0; ft] (cldk_cons_tile_pre kr) ++
      flat_map (fun ck =>
        let g := ft * C + ck in
        let s_prev := (g + R - 1) mod R in
        cldk_str k c false g [2; 1; ft; ck] (cldk_cons_chunk_pre kr) ++
        cldk_str k c false g [2; 2; ft; ck]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (cldk_cons_par kr) (cldk_ticks kr))) ++
        [ActWgmmaFence r] ++
        cldk_str k c false g [2; 4; ft; ck] (cldk_cons_chunk_iss kr) ++
        [ActWgmmaCommit r] ++
        cldk_str k c false g [2; 5; ft; ck] (cldk_cons_chunk_mid kr) ++
        (if negb (ck =? 0) then
           [ActWgmmaWait r 1] ++
           cldk_str k c false g [2; 6; ft; ck]
             (AsyncNvvm (NvvmMbarArriveStage (cldk_prev_tok kr) (mk_mbar_ref R) (R - 1) None)) ++
           [ActMbarArriveWarps r (cld_mempty cldk_cp (1 - k) s_prev)]
         else []))
        (seq 0 C) ++
      [ActWgmmaWait r 0] ++
      cldk_str k c false g_end [2; 7; ft]
        (AsyncNvvm (NvvmMbarArriveStage (cldk_last_tok kr) (mk_mbar_ref R) (R - 1) None)) ++
      [ActMbarArriveWarps r (cld_mempty cldk_cp (1 - k) s_last)] ++
      cldk_epi_for_tile k c ft kr.

    Definition cldk_role_list (k lr : nat) (kr : cldkernel) : list epoch_action :=
      cldk_str k lr false 0 [0; 0] (cldk_init kr) ++
      (if lr =? n_cons then cld_mbar_init_acts cldk_cp k else []) ++
      [cld_bar0 cldk_cp k] ++
      csync cldk_layout ::
      (if lr <? n_cons then
         cldk_str k lr false 0 [2] (cldk_cons_pre kr) ++
         flat_map (fun ft => cldk_cons_tile_trace k lr ft kr) (seq 0 (cldk_total_tiles kr))
       else
         cldk_str k n_cons false 0 [1] (cldk_prod_pre kr) ++
         flat_map (fun ft => cldk_prod_tile_trace k ft kr) (seq 0 (cldk_total_tiles kr))) ++
      [csync cldk_layout].

    Definition cldk_role_lists (kr : cldkernel) : list (list epoch_action) :=
      map (fun r => cldk_role_list (r / cldk_n_roles_cta) (r mod cldk_n_roles_cta) kr)
          (seq 0 (2 * cldk_n_roles_cta)).

    Definition cldk_trace (kr : cldkernel) : role_progs :=
      progs_of_lists (cldk_role_lists kr).
  End Trace.

  (** ** 5. Soundness Proof: [cldk_okb] -> [cld_program_sound] *)

  Section Sound.
    Hypothesis Hlay : cldk_lay_okb = true.

    Lemma nodupb_NoDup : forall xs, nodupb xs = true -> NoDup xs.
    Proof.
      induction xs as [|x xs IH]; intro H; [constructor|].
      cbn [nodupb] in H; apply andb_prop in H as [Hni Hnd].
      constructor; [|exact (IH Hnd)]; intro Hin; apply nat_in_list_true_iff in Hin; rewrite Hin in Hni; discriminate.
    Qed.

    Lemma cldk_list_max_ge : forall xs x, In x xs -> x <= list_max xs.
    Proof.
      induction xs as [|a xs IH]; intros x Hin; [contradiction|].
      unfold list_max; cbn [fold_right]; fold (list_max xs).
      destruct Hin as [<- | Hin]; [lia | specialize (IH x Hin); lia].
    Qed.

    Lemma cldk_lay_parts :
      1 <= n_cons /\ n_cons <= 2 /\ 2 <= R /\
      mc_b0 <> [] /\ mc_b1 <> [] /\
      NoDup cldk_all_bufs /\
      (forall a b, In a cldk_all_bufs -> In b cldk_all_bufs ->
        a = b \/ base a + cldk_buf_span a <= base b \/ base b + cldk_buf_span b <= base a) /\
      rs_roles rs = seq 0 (S n_cons) /\ rs_num_stages rs = R /\ rs_mbar_depth rs = R /\
      rs_parity_phased rs = true /\ rs_parity_flip rs 0 = false /\ rs_parity_flip rs R = true /\
      (forall b, In b cldk_all_stage_b -> rs_slot_depth rs b = R) /\
      (forall c b, c < n_cons -> In b (bulk_b c) -> rs_slot_depth rs b = 1) /\
      (forall c b, c < n_cons -> In b (carry_b c) -> rs_slot_depth rs b = 1) /\
      (forall s, s < R -> rs_tokens rs s = length local_b + length mc_b0 + length mc_b1).
    Proof.
      unfold cldk_lay_okb, cldk_bufs_disjb in Hlay.
      repeat rewrite andb_true_iff in Hlay.
      destruct Hlay as (((((((((((((((H1 & H2) & H3) & H4) & H5) & [Hnd Hdisj]) & Hroles) & Hns) & Hmd) & Hpp) & Hpf0) & HpfR) & Hsd) & Hbd) & Hcd) & Htok).
      apply Nat.leb_le in H1, H2, H3. apply Nat.eqb_eq in Hns, Hmd. apply negb_true_iff in Hpf0.
      assert (Hm0 : mc_b0 <> []) by (destruct mc_b0; discriminate).
      assert (Hm1 : mc_b1 <> []) by (destruct mc_b1; discriminate).
      repeat match goal with |- _ /\ _ => split end; try assumption.
      - exact (nodupb_NoDup _ Hnd).
      - intros a b Ha Hb; rewrite forallb_forall in Hdisj; pose proof (Hdisj a Ha) as Hda;
          rewrite forallb_forall in Hda; pose proof (Hda b Hb) as Hdab; rewrite !orb_true_iff in Hdab;
          destruct Hdab as [[Heq | Hl1] | Hl2];
          [left; apply Nat.eqb_eq; exact Heq | right; left; apply Nat.leb_le; exact Hl1 | right; right; apply Nat.leb_le; exact Hl2].
      - exact (proj1 (nat_list_eqb_eq _ _) Hroles).
      - intros b Hb; rewrite forallb_forall in Hsd; apply Nat.eqb_eq; exact (Hsd b Hb).
      - intros c b Hc Hb; rewrite forallb_forall in Hbd; pose proof (Hbd c (proj2 (in_seq n_cons 0 c) ltac:(lia))) as Hbc;
          rewrite forallb_forall in Hbc; apply Nat.eqb_eq; exact (Hbc b Hb).
      - intros c b Hc Hb; rewrite forallb_forall in Hcd; pose proof (Hcd c (proj2 (in_seq n_cons 0 c) ltac:(lia))) as Hcc;
          rewrite forallb_forall in Hcc; apply Nat.eqb_eq; exact (Hcc b Hb).
      - intros s Hs; rewrite forallb_forall in Htok; apply Nat.eqb_eq; exact (Htok s (proj2 (in_seq R 0 s) ltac:(lia))).
    Qed.

    Lemma cldk_in_all_bufs_stage : forall b, In b cldk_all_stage_b -> In b cldk_all_bufs.
    Proof. intros b Hb; unfold cldk_all_bufs; rewrite in_app_iff; left; exact Hb. Qed.

    Lemma cldk_in_all_bufs_bulk : forall c b, c < n_cons -> In b (bulk_b c) -> In b cldk_all_bufs.
    Proof.
      intros c b Hc Hb; unfold cldk_all_bufs; rewrite !in_app_iff; right; left;
        apply in_flat_map; exists c; split; [apply in_seq; lia | exact Hb].
    Qed.

    Lemma cldk_in_all_bufs_carry : forall c b, c < n_cons -> In b (carry_b c) -> In b cldk_all_bufs.
    Proof.
      intros c b Hc Hb; unfold cldk_all_bufs; rewrite !in_app_iff; right; right;
        apply in_flat_map; exists c; split; [apply in_seq; lia | exact Hb].
    Qed.

    Lemma cldk_buf_slot_neq : forall a b oa ob,
      In a cldk_all_bufs -> In b cldk_all_bufs ->
      a <> b -> oa < cldk_buf_span a -> ob < cldk_buf_span b ->
      base a + oa <> base b + ob.
    Proof.
      intros a b oa ob Ha Hb Hne Hoa Hob.
      destruct cldk_lay_parts as (_ & _ & _ & _ & _ & _ & Hdisj & _).
      destruct (Hdisj a b Ha Hb) as [Heq | [H1 | H2]]; [contradiction | lia | lia].
    Qed.

    Lemma NoDup_app_r : forall (l1 l2 : list nat), NoDup (l1 ++ l2) -> NoDup l2.
    Proof. intros l1; induction l1; intros l2 H; cbn in *; [exact H | inversion H; subst; exact (IHl1 l2 H3)]. Qed.

    Lemma NoDup_app_disj : forall (l1 l2 : list nat) y, NoDup (l1 ++ l2) -> In y l1 -> ~ In y l2.
    Proof.
      intros l1; induction l1; intros l2 y H Hy; [contradiction|];
        inversion H as [|? ? Hni Hnd']; subst; destruct Hy as [<- | Hy];
        [intro H2; apply Hni, in_or_app; right; exact H2 | exact (IHl1 l2 y Hnd' Hy)].
    Qed.

    Lemma cldk_cp_wf : cld_wf cldk_cp.
    Proof.
      destruct cldk_lay_parts as (Hnc1 & Hnc2 & HR & Hm0 & Hm1 & Hnd_all & Hdisj & _ & _ & _ & _ & _ & _ & Hsd & Hbd & Hcd & _).
      assert (Hnd_stg : NoDup cldk_all_stage_b).
      { unfold cldk_all_bufs in Hnd_all; clear - Hnd_all; induction cldk_all_stage_b as [|x xs IH]; [constructor|];
          inversion Hnd_all as [|? ? Hni Hnd']; subst; constructor; [intro Hin; apply Hni, in_or_app; left; exact Hin | exact (IH Hnd')]. }
      constructor; cbn [cld_n_cons cld_R cld_S cld_local_slots cld_mc_slots cld_bulk_slots cld_carry_slots cldk_cp];
        try assumption; try (unfold cldk_S; lia).
      - intros k s Hk Hs; unfold cld_stage_slots; cbn [cld_local_slots cld_mc_slots cldk_cp].
        intro Heq; apply app_eq_nil in Heq as [_ Heq]; apply app_eq_nil in Heq as [Heq _].
        destruct mc_b0; [contradiction | discriminate].
      - intros k s Hk Hs; destruct (Nat.eqb_spec k 0); [destruct mc_b0; [contradiction | discriminate] | destruct mc_b1; [contradiction | discriminate]].
      - intros k s Hk Hs; unfold cld_stage_slots; cbn [cld_local_slots cld_mc_slots cldk_cp].
        cbn [Nat.eqb]; rewrite <- !map_app; fold cldk_all_stage_b.
        assert (Hsub : forall b, In b cldk_all_stage_b -> In b cldk_all_bufs) by exact cldk_in_all_bufs_stage.
        clear - Hnd_stg Hdisj Hsd Hsub Hs HR.
        induction cldk_all_stage_b as [|a l IH]; [constructor|].
        inversion Hnd_stg as [|? ? Hni Hnd']; subst; cbn [map]; constructor.
        + intro Hin; apply in_map_iff in Hin as [b [Heq Hb]].
          assert (Hne : a <> b) by (intro E; subst; contradiction).
          pose proof (Hsd a (or_introl eq_refl)); pose proof (Hsd b (or_intror Hb)).
          unfold cldk_buf_span in *; destruct (Hdisj a b (Hsub a (or_introl eq_refl)) (Hsub b (or_intror Hb))) as [? | [? | ?]]; [contradiction | lia | lia].
        + apply IH; [intros b Hb; apply Hsd; right; exact Hb | exact Hnd' | intros b Hb; apply Hsub; right; exact Hb].
      - intros k s Hk Hs; unfold cld_stage_slots; cbn [cld_local_slots cld_mc_slots cldk_cp].
        cbn [Nat.eqb]; rewrite <- !map_app; fold cldk_all_stage_b.
        apply Forall_forall; intros x Hx; apply in_map_iff in Hx as [b [<- Hb]].
        unfold cldk_S, cldk_max_slot.
        assert (Hle : base b + R - 1 <= list_max (map (fun b0 => base b0 + R - 1) cldk_all_stage_b ++ flat_map (fun c => cldk_bulk_slots_of c ++ cldk_carry_slots_of c) (seq 0 n_cons))).
        { apply cldk_list_max_ge, in_or_app; left; apply in_map_iff; exists b; split; auto. }
        lia.
      - intros k s1 s2 x Hk Hs1 Hs2 Hne Hx1 Hx2.
        unfold cld_stage_slots in Hx1, Hx2; cbn [cld_local_slots cld_mc_slots cldk_cp] in Hx1, Hx2.
        cbn [Nat.eqb] in Hx1, Hx2; rewrite <- !map_app in Hx1, Hx2; fold cldk_all_stage_b in Hx1, Hx2.
        apply in_map_iff in Hx1 as [a [Ha1 Ha]]; apply in_map_iff in Hx2 as [b [Hb2 Hb]].
        destruct (Nat.eq_dec a b) as [-> | Hab]; [lia|].
        pose proof (Hsd a Ha); pose proof (Hsd b Hb).
        eapply cldk_buf_slot_neq with (a := a) (b := b) (oa := s1) (ob := s2);
          try (apply cldk_in_all_bufs_stage; assumption); try assumption; unfold cldk_buf_span; lia.
      - (* Bulk slots ok *)
        intros c Hc.
        assert (Hnd_flat_bulk : NoDup (flat_map bulk_b (seq 0 n_cons))).
        { unfold cldk_all_bufs in Hnd_all.
          assert (Hsub : forall l1 l2 l3 : list nat, NoDup (l1 ++ l2 ++ l3) -> NoDup l2).
          { intros l1 l2 l3 H; induction l1; cbn in H; [|inversion H; auto].
            induction l2; [constructor | inversion H; subst; constructor; [intro Hin; apply H2, in_or_app; left; exact Hin | auto]]. }
          exact (Hsub _ _ _ Hnd_all). }
        assert (Hnd_bc : NoDup (bulk_b c)).
        { assert (Hsub : forall ls x, In x ls -> NoDup (flat_map bulk_b ls) -> NoDup (bulk_b x)).
          { intros ls; induction ls as [|y ys IH]; intros x Hin Hnd; [contradiction|]; cbn [flat_map] in Hnd.
            assert (Hsplit : forall l1 l2 : list nat, NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2).
            { intros l1; induction l1; intros l2 H; cbn in *; [split; [constructor | exact H]|];
                inversion H; subst; destruct (IHl1 l2 H3) as [A B]; split; [constructor; [intro Hin0; apply H2, in_or_app; left; exact Hin0 | exact A] | exact B]. }
            destruct (Hsplit _ _ Hnd) as [H1 H2]; destruct Hin as [-> | Hin]; [exact H1 | exact (IH x Hin H2)]. }
          exact (Hsub (seq 0 n_cons) c (proj2 (in_seq n_cons 0 c) ltac:(lia)) Hnd_flat_bulk). }
        split; [|split].
        + unfold cldk_bulk_slots_of.
          assert (Hsub : forall b, In b (bulk_b c) -> In b cldk_all_bufs /\ rs_slot_depth rs b = 1)
            by (intros b Hb; split; [exact (cldk_in_all_bufs_bulk c b Hc Hb) | exact (Hbd c b Hc Hb)]).
          clear - Hnd_bc Hdisj Hsub.
          induction (bulk_b c) as [|a l IH]; [constructor|]; inversion Hnd_bc as [|? ? Hni Hnd']; subst; cbn [map]; constructor.
          * intro Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            destruct (Hsub a (or_introl eq_refl)) as [Ha_in Hda]; destruct (Hsub b (or_intror Hb)) as [Hb_in Hdb].
            assert (Hne : a <> b) by (intro E; subst; contradiction).
            unfold cldk_buf_span in *; destruct (Hdisj a b Ha_in Hb_in) as [? | [? | ?]]; [contradiction | lia | lia].
          * apply IH; [exact Hnd' | intros b Hb; apply Hsub; right; exact Hb].
        + apply Forall_forall; intros x Hx; unfold cldk_S, cldk_max_slot.
          assert (Hle : x <= cldk_max_slot).
          { unfold cldk_max_slot; apply cldk_list_max_ge, in_or_app; right; apply in_flat_map; exists c; split; [apply in_seq; lia | apply in_or_app; left; exact Hx]. }
          unfold cldk_max_slot in Hle; lia.
        + intros x Hx; unfold cldk_bulk_slots_of in Hx; apply in_map_iff in Hx as [a [<- Ha]].
          pose proof (Hbd c a Hc Ha) as Hda.
          split; [|split].
          * intros k s Hk Hs Hin; unfold cld_stage_slots in Hin; cbn [cld_local_slots cld_mc_slots cldk_cp] in Hin;
              cbn [Nat.eqb] in Hin; rewrite <- !map_app in Hin; fold cldk_all_stage_b in Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Hne : a <> b).
            { intro E; subst b; unfold cldk_all_bufs in Hnd_all.
              eapply NoDup_app_disj; [exact Hnd_all | exact Hb | apply in_or_app; left; apply in_flat_map; exists c; split; [apply in_seq; lia | exact Ha]]. }
            pose proof (Hsd b Hb);
              pose proof (cldk_buf_slot_neq a b 0 s (cldk_in_all_bufs_bulk c a Hc Ha) (cldk_in_all_bufs_stage b Hb) Hne ltac:(unfold cldk_buf_span; lia) ltac:(unfold cldk_buf_span; lia)); lia.
          * intros c' Hc' Hnec Hin; unfold cldk_bulk_slots_of in Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Hne : a <> b).
            { intro E; subst b.
              assert (Hfm_disj : forall ls c1 c2 y, NoDup ls -> NoDup (flat_map bulk_b ls) -> In c1 ls -> In c2 ls -> c1 <> c2 -> In y (bulk_b c1) -> ~ In y (bulk_b c2)).
              { intros ls; induction ls as [|z zs IH]; intros c1 c2 y Hndl Hndf H1 H2 Hne12 Hy1; [contradiction|].
                inversion Hndl as [|? ? Hniz Hndl']; subst; cbn [flat_map] in Hndf.
                destruct H1 as [<- | H1]; destruct H2 as [<- | H2]; try contradiction.
                - intro Hy2; eapply NoDup_app_disj; [exact Hndf | exact Hy1 | apply in_flat_map; exists c2; split; assumption].
                - intro Hy2; eapply NoDup_app_disj; [exact Hndf | exact Hy2 | apply in_flat_map; exists c1; split; assumption].
                - exact (IH c1 c2 y Hndl' (NoDup_app_r _ _ Hndf) H1 H2 Hne12 Hy1). }
              eapply Hfm_disj with (ls := seq 0 n_cons) (c1 := c) (c2 := c'); [apply seq_NoDup | exact Hnd_flat_bulk | apply in_seq; lia | apply in_seq; lia | exact (not_eq_sym Hnec) | exact Ha | exact Hb]. }
            pose proof (Hbd c' b Hc' Hb);
              pose proof (cldk_buf_slot_neq a b 0 0 (cldk_in_all_bufs_bulk c a Hc Ha) (cldk_in_all_bufs_bulk c' b Hc' Hb) Hne ltac:(unfold cldk_buf_span; lia) ltac:(unfold cldk_buf_span; lia)); lia.
          * intros c' Hc' Hin; unfold cldk_carry_slots_of in Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Hne : a <> b).
            { intro E; subst b; unfold cldk_all_bufs in Hnd_all.
              eapply NoDup_app_disj; [exact (NoDup_app_r _ _ Hnd_all) | apply in_flat_map; exists c; split; [apply in_seq; lia | exact Ha] | apply in_flat_map; exists c'; split; [apply in_seq; lia | exact Hb]]. }
            pose proof (Hcd c' b Hc' Hb);
              pose proof (cldk_buf_slot_neq a b 0 0 (cldk_in_all_bufs_bulk c a Hc Ha) (cldk_in_all_bufs_carry c' b Hc' Hb) Hne ltac:(unfold cldk_buf_span; lia) ltac:(unfold cldk_buf_span; lia)); lia.
      - (* Carry slots ok *)
        intros c Hc.
        assert (Hnd_flat_carry : NoDup (flat_map carry_b (seq 0 n_cons)))
          by exact (NoDup_app_r _ _ (NoDup_app_r _ _ Hnd_all)).
        assert (Hnd_cc : NoDup (carry_b c)).
        { assert (Hsub : forall ls x, In x ls -> NoDup (flat_map carry_b ls) -> NoDup (carry_b x)).
          { intros ls; induction ls as [|y ys IH]; intros x Hin Hnd; [contradiction|]; cbn [flat_map] in Hnd.
            assert (Hsplit : forall l1 l2 : list nat, NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2).
            { intros l1; induction l1; intros l2 H; cbn in *; [split; [constructor | exact H]|];
                inversion H; subst; destruct (IHl1 l2 H3) as [A B]; split; [constructor; [intro Hin0; apply H2, in_or_app; left; exact Hin0 | exact A] | exact B]. }
            destruct (Hsplit _ _ Hnd) as [H1 H2]; destruct Hin as [-> | Hin]; [exact H1 | exact (IH x Hin H2)]. }
          exact (Hsub (seq 0 n_cons) c (proj2 (in_seq n_cons 0 c) ltac:(lia)) Hnd_flat_carry). }
        split; [|split].
        + unfold cldk_carry_slots_of.
          assert (Hsub : forall b, In b (carry_b c) -> In b cldk_all_bufs /\ rs_slot_depth rs b = 1)
            by (intros b Hb; split; [exact (cldk_in_all_bufs_carry c b Hc Hb) | exact (Hcd c b Hc Hb)]).
          clear - Hnd_cc Hdisj Hsub.
          induction (carry_b c) as [|a l IH]; [constructor|]; inversion Hnd_cc as [|? ? Hni Hnd']; subst; cbn [map]; constructor.
          * intro Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            destruct (Hsub a (or_introl eq_refl)) as [Ha_in Hda]; destruct (Hsub b (or_intror Hb)) as [Hb_in Hdb].
            assert (Hne : a <> b) by (intro E; subst; contradiction).
            unfold cldk_buf_span in *; destruct (Hdisj a b Ha_in Hb_in) as [? | [? | ?]]; [contradiction | lia | lia].
          * apply IH; [exact Hnd' | intros b Hb; apply Hsub; right; exact Hb].
        + apply Forall_forall; intros x Hx; unfold cldk_S, cldk_max_slot.
          assert (Hle : x <= cldk_max_slot)
            by (unfold cldk_max_slot; apply cldk_list_max_ge, in_or_app; right; apply in_flat_map; exists c; split; [apply in_seq; lia | apply in_or_app; right; exact Hx]).
          unfold cldk_max_slot in Hle; lia.
        + intros x Hx; unfold cldk_carry_slots_of in Hx; apply in_map_iff in Hx as [a [<- Ha]].
          pose proof (Hcd c a Hc Ha) as Hda.
          split.
          * intros k s Hk Hs Hin; unfold cld_stage_slots in Hin; cbn [cld_local_slots cld_mc_slots cldk_cp] in Hin;
              cbn [Nat.eqb] in Hin; rewrite <- !map_app in Hin; fold cldk_all_stage_b in Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Hne : a <> b).
            { intro E; subst b; unfold cldk_all_bufs in Hnd_all.
              eapply NoDup_app_disj; [exact Hnd_all | exact Hb | apply in_or_app; right; apply in_flat_map; exists c; split; [apply in_seq; lia | exact Ha]]. }
            pose proof (Hsd b Hb);
              pose proof (cldk_buf_slot_neq a b 0 s (cldk_in_all_bufs_carry c a Hc Ha) (cldk_in_all_bufs_stage b Hb) Hne ltac:(unfold cldk_buf_span; lia) ltac:(unfold cldk_buf_span; lia)); lia.
          * intros c' Hc' Hnec Hin; unfold cldk_carry_slots_of in Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Hne : a <> b).
            { intro E; subst b.
              assert (Hfm_disj : forall ls c1 c2 y, NoDup ls -> NoDup (flat_map carry_b ls) -> In c1 ls -> In c2 ls -> c1 <> c2 -> In y (carry_b c1) -> ~ In y (carry_b c2)).
              { intros ls; induction ls as [|z zs IH]; intros c1 c2 y Hndl Hndf H1 H2 Hne12 Hy1; [contradiction|].
                inversion Hndl as [|? ? Hniz Hndl']; subst; cbn [flat_map] in Hndf.
                destruct H1 as [<- | H1]; destruct H2 as [<- | H2]; try contradiction.
                - intro Hy2; eapply NoDup_app_disj; [exact Hndf | exact Hy1 | apply in_flat_map; exists c2; split; assumption].
                - intro Hy2; eapply NoDup_app_disj; [exact Hndf | exact Hy2 | apply in_flat_map; exists c1; split; assumption].
                - exact (IH c1 c2 y Hndl' (NoDup_app_r _ _ Hndf) H1 H2 Hne12 Hy1). }
              eapply Hfm_disj with (ls := seq 0 n_cons) (c1 := c) (c2 := c'); [apply seq_NoDup | exact Hnd_flat_carry | apply in_seq; lia | apply in_seq; lia | exact (not_eq_sym Hnec) | exact Ha | exact Hb]. }
            pose proof (Hcd c' b Hc' Hb);
              pose proof (cldk_buf_slot_neq a b 0 0 (cldk_in_all_bufs_carry c a Hc Ha) (cldk_in_all_bufs_carry c' b Hc' Hb) Hne ltac:(unfold cldk_buf_span; lia) ltac:(unfold cldk_buf_span; lia)); lia.
    Qed.

    (** Lowering helpers for [cldk_sc_okb], [cldk_scx_okb], [cldk_iss_okb], [cldk_tma_plan_okb], and [cldk_epi_plan_okb]. *)

    Lemma cldk_sc_sh_ok : forall k lr bo tc el it p s,
      k < 2 -> lr < S n_cons ->
      cldk_sc_okb s = true ->
      forallb (is_sc_r (cld_role cldk_cp k lr)) (cldk_str bo tc k lr el it p s) = true.
    Proof.
      intros k lr bo tc el it p s Hk Hlr.
      assert (Hsh_r : sr cldk_n_roles_cta k lr = cld_role cldk_cp k lr) by reflexivity.
      revert el it p; induction s using async_stmt_ind'; intros el it p0 Hok; cbn [cldk_sc_okb] in Hok; try discriminate;
        unfold cldk_str; cbn [stmt_trace map].
      - (* AsyncPrim *)
        unfold lower_prim_actions; cbn [flat_map]; rewrite app_nil_r, !map_app, !forallb_app, !map_map; apply andb_true_iff; split;
          apply forallb_forall; intros ? Hin; apply in_map_iff in Hin as [? [<- _]];
          unfold cldk_sh; cbn [sh_act is_sc_r]; rewrite Hsh_r, Nat.eqb_refl; reflexivity.
      - (* AsyncNvvm *)
        apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          destruct op; try discriminate; cbn [lower_nvvm_op flat_map map app] in Ha0; rewrite ?app_nil_r in Ha0;
          repeat match goal with
          | H : In _ (_ ++ _) |- _ => apply in_app_iff in H as [H | H]
          | H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- _]]
          | H : In _ (_ :: _) |- _ => destruct H as [<- | H]
          | H : In _ [] |- _ => contradiction
          end; unfold cldk_sh; cbn [sh_act is_sc_r]; rewrite Hsh_r, Nat.eqb_refl; reflexivity.
      - (* AsyncFor *)
        apply andb_prop in Hok as [_ Hb]; apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          apply in_concat in Ha0 as [xs [Hxs Ha0]]; apply in_map_iff in Hxs as [j [<- _]];
          exact (proj1 (forallb_forall _ _) (IHs _ _ _ Hb) _ (in_map _ _ _ Ha0)).
      - (* AsyncBranchIf *)
        apply andb_prop in Hok as [H1 H2]; destruct (bo p0); [exact (IHs _ _ _ H1) | destruct eo; [match goal with H : forall _ _ _, _ = true -> _ |- _ => exact (H _ _ _ H2) end | reflexivity]].
      - (* AsyncSeq *)
        apply andb_prop in Hok as [H1 H2]; rewrite map_app, forallb_app;
          apply andb_true_iff; split; [exact (IHs1 _ _ _ H1) | exact (IHs2 _ _ _ H2)].
      - (* AsyncSkip *)
        reflexivity.
      - (* AsyncLocalIf *)
        exact (IHs _ _ _ Hok).
      - (* AsyncBranchIfV *)
        apply andb_prop in Hok as [H1 H2]; destruct (bo p0); rewrite !map_app, !forallb_app; apply andb_true_iff; split;
          try exact (IHs1 _ _ _ H1); try exact (IHs2 _ _ _ H2);
          unfold lower_prim_actions; cbn [flat_map]; rewrite app_nil_r, !map_app, !forallb_app, !map_map; apply andb_true_iff; split;
          apply forallb_forall; intros ? Hin; apply in_map_iff in Hin as [? [<- _]];
          unfold cldk_sh; cbn [sh_act is_sc_r]; rewrite Hsh_r, Nat.eqb_refl; reflexivity.
    Qed.

    Lemma cldk_scx_sh_ok : forall k lr bo tc el it p s,
      k < 2 -> lr < S n_cons ->
      cldk_scx_okb s = true ->
      forallb (is_scx_r AR (cld_role cldk_cp k lr)) (cldk_str bo tc k lr el it p s) = true.
    Proof.
      intros k lr bo tc el it p s Hk Hlr.
      assert (Hsh_r : sr cldk_n_roles_cta k lr = cld_role cldk_cp k lr) by reflexivity.
      assert (Hnoar : forall xs, cldk_no_ar xs = true -> forall x, In x xs -> negb (nat_in_list x AR) = true)
        by (intros xs H x Hx; unfold cldk_no_ar in H; rewrite forallb_forall in H; exact (H x Hx)).
      revert el it p; induction s using async_stmt_ind'; intros el it p0 Hok; cbn [cldk_scx_okb] in Hok; try discriminate;
        unfold cldk_str; cbn [stmt_trace map].
      - (* AsyncPrim *)
        unfold lower_prim_actions; cbn [flat_map]; rewrite app_nil_r, !map_app, !forallb_app, !map_map; apply andb_true_iff; split;
          apply forallb_forall; intros ? Hin; apply in_map_iff in Hin as [y [<- Hy]];
          unfold cldk_sh; cbn [sh_act is_scx_r]; rewrite Hsh_r, Nat.eqb_refl;
          apply (Hnoar _ Hok (fst y)); rewrite in_app_iff; [left | right]; apply in_map; exact Hy.
      - (* AsyncNvvm *)
        apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          destruct op; try discriminate; cbn [lower_nvvm_op flat_map map app] in Ha0; rewrite ?app_nil_r in Ha0;
          repeat match goal with
          | H : In _ (_ ++ _) |- _ => apply in_app_iff in H as [H | H]
          | H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- ?]]
          | H : In _ (_ :: _) |- _ => destruct H as [<- | H]
          | H : In _ [] |- _ => contradiction
          end; unfold cldk_sh; cbn [sh_act is_scx_r]; rewrite Hsh_r, Nat.eqb_refl;
          apply (Hnoar _ Hok); rewrite ?in_app_iff; cbn [In]; auto 10.
      - (* AsyncFor *)
        apply andb_prop in Hok as [_ Hb]; apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          apply in_concat in Ha0 as [xs [Hxs Ha0]]; apply in_map_iff in Hxs as [j [<- _]];
          exact (proj1 (forallb_forall _ _) (IHs _ _ _ Hb) _ (in_map _ _ _ Ha0)).
      - (* AsyncBranchIf *)
        apply andb_prop in Hok as [H1 H2]; destruct (bo p0); [exact (IHs _ _ _ H1) | destruct eo; [match goal with H : forall _ _ _, _ = true -> _ |- _ => exact (H _ _ _ H2) end | reflexivity]].
      - (* AsyncSeq *)
        apply andb_prop in Hok as [H1 H2]; rewrite map_app, forallb_app; apply andb_true_iff; split; [exact (IHs1 _ _ _ H1) | exact (IHs2 _ _ _ H2)].
      - (* AsyncSkip *)
        reflexivity.
      - (* AsyncLocalIf *)
        exact (IHs _ _ _ Hok).
      - (* AsyncBranchIfV *)
        apply andb_prop in Hok as [H12 Hno]; apply andb_prop in H12 as [H1 H2]; destruct (bo p0); rewrite !map_app, !forallb_app; apply andb_true_iff; split;
          try exact (IHs1 _ _ _ H1); try exact (IHs2 _ _ _ H2);
          unfold lower_prim_actions, brv_carry_prim; cbn [flat_map primitive_operands primitive_results]; rewrite app_nil_r, !map_app, !forallb_app, !map_map;
          apply andb_true_iff; split;
          apply forallb_forall; intros ? Hin; apply in_map_iff in Hin as [br [<- Hbr]];
          unfold cldk_sh; cbn [sh_act is_scx_r fst]; rewrite Hsh_r, Nat.eqb_refl;
          apply (Hnoar _ Hno); rewrite !in_app_iff; try (left; apply in_map; exact Hbr); try (right; left; apply in_map; exact Hbr); right; right; apply in_map; exact Hbr.
    Qed.

    Lemma cldk_iss_sh_ok : forall k c bo tc it p s,
      k < 2 -> c < n_cons ->
      cldk_iss_okb s = true ->
      forallb (cld_is_iss cldk_cp k c (it mod R)) (cldk_str bo tc k c false it p s) = true.
    Proof.
      intros k c bo tc it p s Hk Hc.
      destruct cldk_lay_parts as (_ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & _).
      assert (Hsh_r : sr cldk_n_roles_cta k c = cld_role cldk_cp k c) by reflexivity.
      assert (Hscx_iss : forall l, forallb (is_scx_r AR (cld_role cldk_cp k c)) l = true -> forallb (cld_is_iss cldk_cp k c (it mod R)) l = true).
      { intros l Hl; apply forallb_forall; intros a Ha; rewrite forallb_forall in Hl; unfold cld_is_iss; cbn [cld_AR cldk_cp]; rewrite (Hl a Ha); reflexivity. }
      assert (Hst_in : forall r, cldk_stage_ref_okb r = true ->
        In (ss cldk_S k (acc_slot_index cldk_cfg r it)) (map (cld_slot cldk_cp k) (cld_stage_slots cldk_cp k (it mod R)))).
      { intros r Hr; unfold cldk_stage_ref_okb in Hr; apply andb_prop in Hr as [Hs0 Hb]; apply Nat.eqb_eq in Hs0; apply nat_in_list_true_iff in Hb.
        cbn [acc_slot_index cldk_cfg ring_spec_cfg]; unfold rs_slot_index; rewrite Hs0, Nat.add_0_r, (Hsd _ Hb).
        apply in_map_iff; exists (base (ssr_buf r) + it mod R); split; [reflexivity|].
        unfold cld_stage_slots; cbn [cld_local_slots cld_mc_slots cldk_cp Nat.eqb]; rewrite <- !map_app; fold cldk_all_stage_b.
        apply in_map with (f := fun b => base b + it mod R); exact Hb. }
      assert (Hst_neq : forall r1 r2, cldk_stage_ref_okb r1 = true -> cldk_stage_ref_okb r2 = true ->
        ssr_buf r1 <> ssr_buf r2 ->
        ss cldk_S k (acc_slot_index cldk_cfg r1 it) <> ss cldk_S k (acc_slot_index cldk_cfg r2 it)).
      { intros r1 r2 Hr1 Hr2 Hne Heq; unfold cldk_stage_ref_okb in Hr1, Hr2;
          apply andb_prop in Hr1 as [Hs1 Hb1]; apply andb_prop in Hr2 as [Hs2 Hb2];
          apply Nat.eqb_eq in Hs1, Hs2; apply nat_in_list_true_iff in Hb1, Hb2.
        cbn [acc_slot_index cldk_cfg ring_spec_cfg] in Heq; unfold rs_slot_index, ss in Heq;
          rewrite Hs1, Hs2, !Nat.add_0_r, (Hsd _ Hb1), (Hsd _ Hb2) in Heq.
        eapply cldk_buf_slot_neq with (a := ssr_buf r1) (b := ssr_buf r2) (oa := it mod R) (ob := it mod R);
          try (apply cldk_in_all_bufs_stage; assumption); try exact Hne;
          try (unfold cldk_buf_span; rewrite Hsd by assumption; apply Nat.mod_upper_bound; lia); lia. }
      revert p; induction s; intros p Hok; cbn [cldk_iss_okb] in Hok;
        try (apply Hscx_iss; apply cldk_scx_sh_ok; [exact Hk | lia | exact Hok]).
      - destruct op; try (apply Hscx_iss; apply cldk_scx_sh_ok; [exact Hk | lia | exact Hok]).
        + (* NvvmWgmmaMmaAsync *)
          apply andb_prop in Hok as [Hok Har]; apply andb_prop in Hok as [Hok Hne]; apply andb_prop in Hok as [Hsa Hsb].
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold cldk_str; cbn [stmt_trace lower_nvvm_op flat_map map app]; rewrite ?app_nil_r;
            unfold cldk_sh, cld_is_iss; cbn [sh_act sls map forallb is_scx_r cld_AR cldk_cp];
          rewrite Hsh_r, Nat.eqb_refl, Har; cbn [andb orb].
          rewrite (proj2 (nat_in_list_true_iff _ _) (Hst_in _ Hsa)), (proj2 (nat_in_list_true_iff _ _) (Hst_in _ Hsb)).
          cbn [nodupb nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq _ _) (Hst_neq _ _ Hsa Hsb Hne)); reflexivity.
        + (* NvvmWgmmaMmaAsyncDesc *)
          apply andb_prop in Hok as [Hok Hno]; apply andb_prop in Hok as [Hok Har]; apply andb_prop in Hok as [Hok Hne]; apply andb_prop in Hok as [Hsa Hsb].
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold cldk_no_ar in Hno; cbn [forallb] in Hno; apply andb_prop in Hno as [Hda Hdb]; rewrite andb_true_r in Hdb.
          unfold cldk_str; cbn [stmt_trace lower_nvvm_op flat_map map app]; rewrite ?app_nil_r;
            unfold cldk_sh, cld_is_iss; cbn [sh_act sls map forallb is_scx_r cld_AR cldk_cp];
          rewrite Hsh_r, !Nat.eqb_refl, Hda, Hdb, Har; cbn [andb orb].
          rewrite (proj2 (nat_in_list_true_iff _ _) (Hst_in _ Hsa)), (proj2 (nat_in_list_true_iff _ _) (Hst_in _ Hsb)).
          cbn [nodupb nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq _ _) (Hst_neq _ _ Hsa Hsb Hne)); reflexivity.
      - apply andb_prop in Hok as [H1 H2]; unfold cldk_str; cbn [stmt_trace]; rewrite map_app, forallb_app;
          apply andb_true_iff; split; [exact (IHs1 _ H1) | exact (IHs2 _ H2)].
    Qed.

    Lemma cldk_tma_plan_eq : forall k it tp,
      k < 2 -> cldk_tma_plan_okb tp = true ->
      cldk_tma_plan_trace k it tp = cld_prod_tma_acts cldk_cp k (it mod R).
    Proof.
      intros k it tp Hk Hok; destruct cldk_lay_parts as (_ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
      unfold cldk_tma_plan_okb in Hok.
      apply andb_prop in Hok as [Hok Hmc1]; apply andb_prop in Hok as [Hok Hlen1];
        apply andb_prop in Hok as [Hok Hmc0]; apply andb_prop in Hok as [Hok Hlen0];
        apply andb_prop in Hok as [HlenL Hloc].
      apply Nat.eqb_eq in HlenL, Hlen0, Hlen1.
      unfold cldk_tma_plan_trace, cld_prod_tma_acts; cbn [cld_local_slots cld_mc_slots cldk_cp].
      assert (Hloc_eq : flat_map (cldk_tma_op_trace k it) (ctp_local tp) =
        map (fun x => ActMbarTmaIssue (cld_prod cldk_cp k) (cld_mfull cldk_cp k (it mod R)) [cld_slot cldk_cp k x])
            (map (fun b => base b + it mod R) local_b)).
      { clear - HlenL Hloc. revert HlenL Hloc; generalize (ctp_local tp) as ops, local_b as bs.
        induction ops as [|op ops IH]; intros [|b bs] Hlen Hf; try discriminate; [reflexivity|].
        cbn [combine forallb] in Hf; apply andb_prop in Hf as [Hop Hf]; cbn [length] in Hlen.
        cbn [flat_map map]; rewrite <- (IH bs ltac:(lia) Hf); clear - Hop.
        destruct op; cbn [cldk_local_tma_okb] in Hop; try discriminate;
          destruct multicast_mask; try discriminate;
          apply andb_prop in Hop as [Hop _]; apply andb_prop in Hop as [Hb _]; apply Nat.eqb_eq in Hb; cbn [fst] in Hb; cbn [cldk_tma_op_trace app]; rewrite Hb; reflexivity. }
      assert (Hmc_eq : forall ops bs, length ops = length bs ->
        forallb (fun bo => cldk_mc_tma_okb k (fst bo) (snd bo)) (combine bs ops) = true ->
        flat_map (cldk_tma_op_trace k it) ops =
        flat_map (fun x =>
          [ActMbarTmaIssue (cld_prod cldk_cp k) (cld_mfull cldk_cp k (it mod R)) [cld_slot cldk_cp k x];
           ActMbarTmaIssue (cld_prod cldk_cp k) (cld_mfull cldk_cp (1 - k) (it mod R)) [cld_slot cldk_cp (1 - k) x]])
          (map (fun b => base b + it mod R) bs)).
      { intros ops; induction ops as [|op ops IH]; intros [|b bs] Hlen Hf; try discriminate; [reflexivity|].
        cbn [combine forallb] in Hf; apply andb_prop in Hf as [Hop Hf]; cbn [length] in Hlen.
        cbn [flat_map map]; rewrite <- (IH bs ltac:(lia) Hf); clear - Hop.
        destruct op; cbn [cldk_mc_tma_okb] in Hop; try discriminate;
          destruct multicast_mask; try discriminate;
          apply andb_prop in Hop as [Hop _]; apply andb_prop in Hop as [Hb Hs0]; apply Nat.eqb_eq in Hb, Hs0; cbn [fst] in Hb;
          cbn [cldk_tma_op_trace]; unfold cldk_mc_slot; rewrite Hs0, Nat.add_0_r, Hb; reflexivity. }
      rewrite Hloc_eq; f_equal; destruct k as [|[|?]]; [| |lia].
      - cbn [Nat.eqb]; destruct (ctp_mc_rank0 tp) as [[_ op]|]; cbn [app];
          [rewrite <- (Hmc_eq (op :: ctp_mc_both tp) mc_b0 Hlen0 Hmc0); reflexivity
          |rewrite <- (Hmc_eq (ctp_mc_both tp) mc_b0 Hlen0 Hmc0); reflexivity].
      - cbn [Nat.eqb]; destruct (ctp_mc_rank0 tp) as [[_ op]|]; cbn [app];
          exact (Hmc_eq (ctp_mc_both tp) mc_b1 Hlen1 Hmc1).
    Qed.

    Fixpoint seq_path (p : list nat) (n : nat) : list nat :=
      match n with
      | 0 => p ++ [0]
      | S m => seq_path (p ++ [1]) m
      end.

    (** Lowering a checked [cldk_epi_stmt] to its [cld_epi_item]. *)
    Definition lower_epi_item (bo : list nat -> bool) (tc : list nat -> nat)
        (k c : nat) (p : list nat) (it : cldk_epi_stmt) : cld_epi_item :=
      let r := cld_role cldk_cp k c in
      match it with
      | CkEpiSc s => CldEpiSc (cldk_str bo tc k c false 0 p s)
      | CkEpiBulk pre store_op _ bulk_op _ _ post =>
          match store_op with
          | NvvmSmemStoreN _ sr w0 ws =>
              CldEpiBulk
                [(cldk_str bo tc k c false 0 (seq_path p 0) pre ++
                  map (ActScalarRegRead r) (map fst (smem_store_words w0 ws)),
                  base (ssr_buf sr))]
                (cldk_str bo tc k c false 0 (seq_path p 6) post)
          | NvvmSmemStoreVec2N _ sr w0 ws =>
              CldEpiBulk
                [(cldk_str bo tc k c false 0 (seq_path p 0) pre ++
                  flat_map (fun x => [ActScalarRegRead r (fst (fst x)); ActScalarRegRead r (snd (fst x))]) (w0 :: ws),
                  base (ssr_buf sr))]
                (cldk_str bo tc k c false 0 (seq_path p 6) post)
          | _ => CldEpiSc []
          end
      | CkEpiCarryWrite cb pre store_op post =>
          match store_op with
          | NvvmSmemStoreN _ _ w0 ws =>
              CldEpiCarryWrite (base cb)
                (cldk_str bo tc k c false 0 (seq_path p 0) pre ++
                 map (ActScalarRegRead r) (map fst (smem_store_words w0 ws)))
                (cldk_str bo tc k c false 0 (seq_path p 2) post)
          | NvvmSmemStoreVec4N _ _ w0 ws =>
              CldEpiCarryWrite (base cb)
                (cldk_str bo tc k c false 0 (seq_path p 0) pre ++
                 flat_map (fun x => let '(v0, v1, v2, v3) := fst x in
                   [ActScalarRegRead r v0; ActScalarRegRead r v1; ActScalarRegRead r v2; ActScalarRegRead r v3]) (w0 :: ws))
                (cldk_str bo tc k c false 0 (seq_path p 2) post)
          | _ => CldEpiSc []
          end
      | CkEpiCarryRead cb pre load_op post =>
          match load_op with
          | NvvmSmemLoadAt _ dst _ _ =>
              CldEpiCarryRead (base cb)
                (cldk_str bo tc k c false 0 (seq_path p 0) pre)
                (ActScalarRegWrite r dst :: cldk_str bo tc k c false 0 (seq_path p 2) post)
          | NvvmSmemLoadVec4At _ d0 d1 d2 d3 _ _ =>
              CldEpiCarryRead (base cb)
                (cldk_str bo tc k c false 0 (seq_path p 0) pre)
                ([ActScalarRegWrite r d0; ActScalarRegWrite r d1; ActScalarRegWrite r d2; ActScalarRegWrite r d3] ++
                 cldk_str bo tc k c false 0 (seq_path p 2) post)
          | _ => CldEpiSc []
          end
      | CkEpiConsBar _ _ => CldEpiConsBar
      end.

    Lemma lower_epi_item_sound : forall bo tc k c p w cl it w' cl',
      k < 2 -> c < n_cons ->
      cldk_epi_item_check c w cl it = Some (w', cl') ->
      let li := lower_epi_item bo tc k c p it in
      cldk_epi_stmt_trace bo tc k c p it = cld_epi_item_acts cldk_cp k c li /\
      cld_epi_item_ok cldk_cp k c w li /\
      cld_epi_item_clean cl li /\
      (forall x, cld_epi_step_written w li x = w' x) /\
      (forall x, cld_epi_step_clean cl li x = cl' x).
    Proof.
      intros bo tc k c p w cl it w' cl' Hk Hc Hchk.
      destruct cldk_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbd & Hcd & _).
      assert (Hsh_r : sr cldk_n_roles_cta k c = cld_role cldk_cp k c) by reflexivity.
      assert (Hsc_rd : forall xs, forallb (is_sc_r (cld_role cldk_cp k c)) (map (ActScalarRegRead (cld_role cldk_cp k c)) xs) = true)
        by (intro xs; apply forallb_forall; intros ? Hin; apply in_map_iff in Hin as [? [<- _]]; cbn; apply Nat.eqb_refl).
      assert (Hsc_rd2 : forall (xs : list (nat * nat * cp_line)),
        forallb (is_sc_r (cld_role cldk_cp k c))
          (flat_map (fun x => [ActScalarRegRead (cld_role cldk_cp k c) (fst (fst x)); ActScalarRegRead (cld_role cldk_cp k c) (snd (fst x))]) xs) = true).
      { intro xs; induction xs as [|x xs IH]; [reflexivity | cbn; rewrite !Nat.eqb_refl; exact IH]. }
      assert (Hsc_rd4 : forall (xs : list (nat * nat * nat * nat * cp_line)),
        forallb (is_sc_r (cld_role cldk_cp k c))
          (flat_map (fun x => let '(v0, v1, v2, v3) := fst x in
            [ActScalarRegRead (cld_role cldk_cp k c) v0; ActScalarRegRead (cld_role cldk_cp k c) v1;
             ActScalarRegRead (cld_role cldk_cp k c) v2; ActScalarRegRead (cld_role cldk_cp k c) v3]) xs) = true).
      { intro xs; induction xs as [|[[[[v0 v1] v2] v3] ?] xs IH]; [reflexivity | cbn; rewrite !Nat.eqb_refl; exact IH]. }
      assert (Hmap_rd2 : forall (xs : list (nat * nat * cp_line)),
        map (cldk_sh k) (flat_map (fun x => [ActScalarRegRead c (fst (fst x)); ActScalarRegRead c (snd (fst x))]) xs) =
        flat_map (fun x => [ActScalarRegRead (cld_role cldk_cp k c) (fst (fst x)); ActScalarRegRead (cld_role cldk_cp k c) (snd (fst x))]) xs).
      { intro xs; induction xs as [|x xs IH]; [reflexivity | cbn; rewrite IH; reflexivity]. }
      assert (Hmap_rd4 : forall (xs : list (nat * nat * nat * nat * cp_line)),
        map (cldk_sh k) (flat_map (fun x => let '(v0, v1, v2, v3) := fst x in
          [ActScalarRegRead c v0; ActScalarRegRead c v1; ActScalarRegRead c v2; ActScalarRegRead c v3]) xs) =
        flat_map (fun x => let '(v0, v1, v2, v3) := fst x in
          [ActScalarRegRead (cld_role cldk_cp k c) v0; ActScalarRegRead (cld_role cldk_cp k c) v1;
           ActScalarRegRead (cld_role cldk_cp k c) v2; ActScalarRegRead (cld_role cldk_cp k c) v3]) xs).
      { intro xs; induction xs as [|[[[[v0 v1] v2] v3] ?] xs IH]; [reflexivity | cbn; rewrite IH; reflexivity]. }
      assert (Hbar_eq : cldk_sh k (ActBarSync (2 + c) [c] 128) = ActBarSync (cld_cons_bar cldk_cp k c) [cld_role cldk_cp k c] 128)
        by reflexivity.
      destruct it; cbn [cldk_epi_item_check] in Hchk.
      - (* CkEpiSc *)
        destruct (cldk_sc_okb s) eqn:Hs; [|discriminate]; injection Hchk as <- <-; cbn [lower_epi_item cld_epi_item_acts cld_epi_item_ok cld_epi_item_clean cld_epi_step_written cld_epi_step_clean].
        repeat match goal with |- _ /\ _ => split end; try exact I; try reflexivity.
        exact (cldk_sc_sh_ok k c bo tc false 0 p s Hk ltac:(lia) Hs).
      - (* CkEpiBulk *)
        destruct (cldk_bulk_slot_of c store_op bulk_op) as [bslot|] eqn:Eb; [|discriminate].
        destruct (cldk_sc_okb pre && cldk_sc_okb post) eqn:Hpp; [|discriminate]; apply andb_prop in Hpp as [Hpre Hpost].
        injection Hchk as <- <-.
        unfold cldk_bulk_slot_of in Eb; destruct store_op; try discriminate; destruct bulk_op; try discriminate;
          (destruct (((ssr_buf dst_slot =? ssr_buf smem_slot) && (ssr_stage dst_slot =? 0) && (ssr_stage smem_slot =? 0)) && nat_in_list (ssr_buf dst_slot) (bulk_b c)) eqn:Ebs; [|discriminate]);
          apply andb_prop in Ebs as [Ebs Hinb]; apply andb_prop in Ebs as [Ebs H0]; apply andb_prop in Ebs as [H2 H1];
          apply Nat.eqb_eq in H0, H1, H2; apply nat_in_list_true_iff in Hinb; rename Hinb into Ebs;
          pose proof (Hbd c (ssr_buf dst_slot) Hc Ebs) as Hdb;
          assert (Hslot_d : acc_slot_index cldk_cfg dst_slot 0 = base (ssr_buf dst_slot))
            by (cbn [acc_slot_index cldk_cfg ring_spec_cfg]; unfold rs_slot_index; rewrite H1, Hdb; cbn; lia);
          assert (Hslot_b : acc_slot_index cldk_cfg smem_slot 0 = base (ssr_buf dst_slot))
            by (cbn [acc_slot_index cldk_cfg ring_spec_cfg]; unfold rs_slot_index; rewrite <- H2, H0, Hdb; cbn; lia);
          cbn [lower_epi_item cld_epi_item_acts cld_epi_item_ok cld_epi_item_clean cld_epi_step_written cld_epi_step_clean];
          repeat match goal with |- _ /\ _ => split end; try exact I; try reflexivity.
        + unfold cldk_epi_stmt_trace, cldk_epi_stmt_to_async, cldk_str, async_seq; cbn [fold_right seq_path stmt_trace lower_nvvm_op flat_map].
          rewrite Hslot_d, Hslot_b, !app_nil_r, !map_app, !map_map;
            cbn [fst snd map app cldk_sh sh_act sls]; rewrite ?Hsh_r, <- !app_assoc; reflexivity.
        + discriminate.
        + constructor; [intro Hin; inversion Hin | constructor].
        + constructor; [split;
            [cbn [fst]; rewrite forallb_app; apply andb_true_iff; split; [exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 0) pre Hk ltac:(lia) Hpre) | apply Hsc_rd]
            |cbn [snd cld_bulk_slots cldk_cp]; unfold cldk_bulk_slots_of; apply in_map; exact Ebs] | constructor].
        + exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 6) post Hk ltac:(lia) Hpost).
        + unfold cldk_epi_stmt_trace, cldk_epi_stmt_to_async, cldk_str, async_seq; cbn [fold_right seq_path stmt_trace lower_nvvm_op flat_map].
          rewrite Hslot_d, Hslot_b, !app_nil_r, !map_app, Hmap_rd2;
            cbn [fst snd map app cldk_sh sh_act sls]; rewrite ?Hsh_r, <- !app_assoc; reflexivity.
        + discriminate.
        + constructor; [intro Hin; inversion Hin | constructor].
        + constructor; [split;
            [cbn [fst]; rewrite forallb_app; apply andb_true_iff; split;
              [exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 0) pre Hk ltac:(lia) Hpre)
              |cbn [flat_map]; rewrite !forallb_app; cbn; rewrite !Nat.eqb_refl; apply Hsc_rd2]
            |cbn [snd cld_bulk_slots cldk_cp]; unfold cldk_bulk_slots_of; apply in_map; exact Ebs] | constructor].
        + exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 6) post Hk ltac:(lia) Hpost).
      - (* CkEpiCarryWrite *)
        destruct (cldk_carry_write_slot_of c slot_reg store_op) as [cslot|] eqn:Ec; [|discriminate].
        destruct (cldk_sc_okb pre && cldk_sc_okb post && cl cslot) eqn:Hpp; [|discriminate];
          apply andb_prop in Hpp as [Hpp Hcl_s]; apply andb_prop in Hpp as [Hpre Hpost]; injection Hchk as <- <-.
        unfold cldk_carry_write_slot_of in Ec; destruct store_op; try discriminate;
          (destruct ((ssr_buf dst_slot =? slot_reg) && (ssr_stage dst_slot =? 0) && nat_in_list slot_reg (carry_b c)) eqn:Ecs; [|discriminate]);
          injection Ec as <-; apply andb_prop in Ecs as [Ecs Hinc]; apply andb_prop in Ecs as [Hbuf Hstg];
          apply Nat.eqb_eq in Hbuf, Hstg; apply nat_in_list_true_iff in Hinc;
          pose proof (Hcd c slot_reg Hc Hinc) as Hdc;
          assert (Hslot_c : acc_slot_index cldk_cfg dst_slot 0 = base slot_reg)
            by (cbn [acc_slot_index cldk_cfg ring_spec_cfg]; unfold rs_slot_index; rewrite Hbuf, Hstg, Hdc; cbn; lia);
          cbn [lower_epi_item cld_epi_item_acts cld_epi_item_ok cld_epi_item_clean cld_epi_step_written cld_epi_step_clean];
          repeat match goal with |- _ /\ _ => split end; try assumption; try reflexivity.
        + unfold cldk_epi_stmt_trace, cldk_epi_stmt_to_async, cldk_str, async_seq; cbn [fold_right seq_path stmt_trace lower_nvvm_op flat_map].
          rewrite Hslot_c, !app_nil_r, !map_app, !map_map, <- !app_assoc;
            cbn [map app cldk_sh sh_act sls]; rewrite ?Hsh_r; reflexivity.
        + cbn [cld_carry_slots cldk_cp]; unfold cldk_carry_slots_of; apply in_map; exact Hinc.
        + rewrite forallb_app; apply andb_true_iff; split; [exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 0) pre Hk ltac:(lia) Hpre) | apply Hsc_rd].
        + exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 2) post Hk ltac:(lia) Hpost).
        + unfold cldk_epi_stmt_trace, cldk_epi_stmt_to_async, cldk_str, async_seq; cbn [fold_right seq_path stmt_trace lower_nvvm_op flat_map].
          rewrite Hslot_c, !app_nil_r, !map_app, Hmap_rd4;
            destruct w0 as [[[[v0 v1] v2] v3] ?]; cbn [fst map app cldk_sh sh_act sls]; rewrite ?Hsh_r, <- !app_assoc; reflexivity.
        + cbn [cld_carry_slots cldk_cp]; unfold cldk_carry_slots_of; apply in_map; exact Hinc.
        + rewrite forallb_app; apply andb_true_iff; split;
            [exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 0) pre Hk ltac:(lia) Hpre)
            |destruct w0 as [[[[v0 v1] v2] v3] ?]; cbn [fst flat_map]; rewrite !forallb_app; cbn; rewrite !Nat.eqb_refl; apply Hsc_rd4].
        + exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 2) post Hk ltac:(lia) Hpost).
      - (* CkEpiCarryRead *)
        destruct (cldk_carry_read_slot_of c slot_reg load_op) as [cslot|] eqn:Ec; [|discriminate].
        destruct (cldk_sc_okb pre && cldk_sc_okb post && w cslot && cl cslot) eqn:Hpp; [|discriminate];
          apply andb_prop in Hpp as [Hpp Hcl_s]; apply andb_prop in Hpp as [Hpp Hw_s]; apply andb_prop in Hpp as [Hpre Hpost]; injection Hchk as <- <-.
        unfold cldk_carry_read_slot_of in Ec; destruct load_op; try discriminate;
          (destruct ((ssr_buf src_slot =? slot_reg) && (ssr_stage src_slot =? 0) && nat_in_list slot_reg (carry_b c)) eqn:Ecs; [|discriminate]);
          injection Ec as <-; apply andb_prop in Ecs as [Ecs Hinc]; apply andb_prop in Ecs as [Hbuf Hstg];
          apply Nat.eqb_eq in Hbuf, Hstg; apply nat_in_list_true_iff in Hinc;
          pose proof (Hcd c slot_reg Hc Hinc) as Hdc;
          assert (Hslot_c : acc_slot_index cldk_cfg src_slot 0 = base slot_reg)
            by (cbn [acc_slot_index cldk_cfg ring_spec_cfg]; unfold rs_slot_index; rewrite Hbuf, Hstg, Hdc; cbn; lia);
          cbn [lower_epi_item cld_epi_item_acts cld_epi_item_ok cld_epi_item_clean cld_epi_step_written cld_epi_step_clean];
          repeat match goal with |- _ /\ _ => split end; try assumption; try reflexivity.
        + unfold cldk_epi_stmt_trace, cldk_epi_stmt_to_async, cldk_str, async_seq; cbn [fold_right seq_path stmt_trace lower_nvvm_op flat_map].
          rewrite Hslot_c, !app_nil_r, !map_app, <- !app_assoc;
            cbn [map app cldk_sh sh_act sls]; rewrite ?Hsh_r; reflexivity.
        + cbn [cld_carry_slots cldk_cp]; unfold cldk_carry_slots_of; apply in_map; exact Hinc.
        + exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 0) pre Hk ltac:(lia) Hpre).
        + cbn [forallb is_sc_r]; rewrite Nat.eqb_refl; exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 2) post Hk ltac:(lia) Hpost).
        + unfold cldk_epi_stmt_trace, cldk_epi_stmt_to_async, cldk_str, async_seq; cbn [fold_right seq_path stmt_trace lower_nvvm_op flat_map].
          rewrite Hslot_c, !app_nil_r, !map_app, <- !app_assoc;
            cbn [map app cldk_sh sh_act sls]; rewrite ?Hsh_r; reflexivity.
        + cbn [cld_carry_slots cldk_cp]; unfold cldk_carry_slots_of; apply in_map; exact Hinc.
        + exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 0) pre Hk ltac:(lia) Hpre).
        + cbn [app forallb is_sc_r]; rewrite !Nat.eqb_refl; exact (cldk_sc_sh_ok k c bo tc false 0 (seq_path p 2) post Hk ltac:(lia) Hpost).
      - (* CkEpiConsBar *)
        injection Hchk as <- <-; cbn [lower_epi_item cld_epi_item_acts cld_epi_item_ok cld_epi_item_clean cld_epi_step_written cld_epi_step_clean].
        repeat match goal with |- _ /\ _ => split end; try exact I; try reflexivity.
    Qed.

    Definition lower_epi_list (bo : list nat -> bool) (tc : list nat -> nat)
        (k c : nat) (p : list nat) (its : list cldk_epi_stmt) : list cld_epi_item :=
      map (fun '(idx, it) => lower_epi_item bo tc k c (p ++ [idx]) it)
          (combine (seq 0 (length its)) its).

    Lemma lower_epi_list_sound_gen : forall bo tc k c p start its w cl w' cl',
      k < 2 -> c < n_cons ->
      cldk_epi_list_check c w cl its = Some (w', cl') ->
      let lis := map (fun '(idx, it) => lower_epi_item bo tc k c (p ++ [idx]) it) (combine (seq start (length its)) its) in
      flat_map (fun '(idx, it) => cldk_epi_stmt_trace bo tc k c (p ++ [idx]) it) (combine (seq start (length its)) its) =
        flat_map (cld_epi_item_acts cldk_cp k c) lis /\
      cld_epi_items_ok cldk_cp k c w lis /\
      cld_epi_items_clean cl lis /\
      (forall x, cld_epi_items_written w lis x = w' x) /\
      (forall x, cld_epi_items_after_clean cl lis x = cl' x).
    Proof.
      intros bo tc k c p start its; revert start; induction its as [|it rest IH]; intros start w cl w' cl' Hk Hc Hchk.
      - cbn in Hchk; injection Hchk as <- <-; repeat split; try exact I; reflexivity.
      - cbn [cldk_epi_list_check] in Hchk; destruct (cldk_epi_item_check c w cl it) as [[w1 cl1]|] eqn:E1; [|discriminate].
        destruct (lower_epi_item_sound bo tc k c (p ++ [start]) w cl it w1 cl1 Hk Hc E1) as (Htr1 & Hok1 & Hcl1 & Hw1 & Hc1).
        destruct (IH (S start) w1 cl1 w' cl' Hk Hc Hchk) as (Htr2 & Hok2 & Hcl2 & Hw2 & Hc2).
        assert (Hext_ok : forall (a b : slot_id -> bool) ls, (forall x, a x = b x) -> cld_epi_items_ok cldk_cp k c a ls -> cld_epi_items_ok cldk_cp k c b ls).
        { intros a b ls; revert a b; induction ls as [|x xs IHs]; intros a b Hab Hx; cbn in *; [exact I|].
          destruct Hx as [H1 H2]; split; [destruct x; cbn in *; rewrite <- ?Hab; exact H1|].
          eapply IHs; [|exact H2]; intro z; destruct x; cbn; try exact (Hab z); destruct (z =? s); try reflexivity; exact (Hab z). }
        assert (Hext_cl : forall (a b : slot_id -> bool) ls, (forall x, a x = b x) -> cld_epi_items_clean a ls -> cld_epi_items_clean b ls).
        { intros a b ls; revert a b; induction ls as [|x xs IHs]; intros a b Hab Hx; cbn in *; [exact I|].
          destruct Hx as [H1 H2]; split; [destruct x; cbn in *; rewrite <- ?Hab; exact H1|].
          eapply IHs; [|exact H2]; intro z; destruct x; cbn; try exact (Hab z); try reflexivity; destruct (z =? s); try reflexivity; exact (Hab z). }
        assert (Hext_w : forall (a b : slot_id -> bool) ls x, (forall z, a z = b z) -> cld_epi_items_written a ls x = cld_epi_items_written b ls x).
        { intros a b ls; revert a b; induction ls as [|y ys IHs]; intros a b x Hab; cbn; [exact (Hab x)|].
          apply IHs; intro z; destruct y; cbn; try exact (Hab z); destruct (z =? s); try reflexivity; exact (Hab z). }
        assert (Hext_c : forall (a b : slot_id -> bool) ls x, (forall z, a z = b z) -> cld_epi_items_after_clean a ls x = cld_epi_items_after_clean b ls x).
        { intros a b ls; revert a b; induction ls as [|y ys IHs]; intros a b x Hab; cbn; [exact (Hab x)|].
          apply IHs; intro z; destruct y; cbn; try exact (Hab z); try reflexivity; destruct (z =? s); try reflexivity; exact (Hab z). }
        cbn [length seq combine map flat_map cld_epi_items_ok cld_epi_items_clean cld_epi_items_written cld_epi_items_after_clean].
        repeat match goal with |- _ /\ _ => split end.
        + rewrite Htr1, Htr2; reflexivity.
        + exact Hok1.
        + eapply Hext_ok; [intro z; symmetry; exact (Hw1 z) | exact Hok2].
        + exact Hcl1.
        + eapply Hext_cl; [intro z; symmetry; exact (Hc1 z) | exact Hcl2].
        + intro x; rewrite (Hext_w _ w1 _ x Hw1); exact (Hw2 x).
        + intro x; rewrite (Hext_c _ cl1 _ x Hc1); exact (Hc2 x).
    Qed.

    Lemma lower_epi_list_sound : forall bo tc k c p its w cl w' cl',
      k < 2 -> c < n_cons ->
      cldk_epi_list_check c w cl its = Some (w', cl') ->
      let lis := lower_epi_list bo tc k c p its in
      cldk_epi_list_trace bo tc k c p its = flat_map (cld_epi_item_acts cldk_cp k c) lis /\
      cld_epi_items_ok cldk_cp k c w lis /\
      cld_epi_items_clean cl lis /\
      (forall x, cld_epi_items_written w lis x = w' x) /\
      (forall x, cld_epi_items_after_clean cl lis x = cl' x).
    Proof.
      intros; exact (lower_epi_list_sound_gen bo tc k c p 0 its w cl w' cl' H H0 H1).
    Qed.

    (** Monotonicity of [cld_epi_items_ok] and [cld_epi_items_clean] under stronger [written]/[clean] on carry slots. *)
    Lemma epi_ok_mono : forall k c (w1 w2 : slot_id -> bool) ls,
      (forall x, In x (cld_carry_slots cldk_cp c) -> w1 x = true -> w2 x = true) ->
      cld_epi_items_ok cldk_cp k c w1 ls -> cld_epi_items_ok cldk_cp k c w2 ls.
    Proof.
      intros k c w1 w2 ls; revert w1 w2; induction ls as [|it rest IH]; intros w1 w2 Hw H; cbn in *; [exact I|].
      destruct H as [H1 H2]; split.
      - destruct it; cbn in *; try exact H1; destruct H1 as (Hin & Hw1 & Hrest); split; try exact Hin; split; try exact Hrest; exact (Hw _ Hin Hw1).
      - eapply IH; [|exact H2]; intros x Hx; destruct it; cbn; try (apply Hw; exact Hx);
          destruct (x =? s); try auto; apply Hw; exact Hx.
    Qed.

    Lemma epi_clean_mono : forall k c (c1 c2 : slot_id -> bool) w ls,
      cld_epi_items_ok cldk_cp k c w ls ->
      (forall x, In x (cld_carry_slots cldk_cp c) -> c1 x = true -> c2 x = true) ->
      cld_epi_items_clean c1 ls -> cld_epi_items_clean c2 ls.
    Proof.
      intros k c c1 c2 w ls; revert c1 c2 w; induction ls as [|it rest IH]; intros c1 c2 w Hok Hc H; cbn in *; [exact I|].
      destruct Hok as [Ho1 Ho2]; destruct H as [H1 H2]; split.
      - destruct it; cbn in *; try exact H1; destruct Ho1 as [Hin _]; exact (Hc _ Hin H1).
      - eapply IH; [exact Ho2 | | exact H2]; intros x Hx; destruct it; cbn; try (apply Hc; exact Hx); try auto;
          destruct (x =? s); try discriminate; apply Hc; exact Hx.
    Qed.

    Lemma epi_written_mono : forall (w1 w2 : slot_id -> bool) ls x,
      (forall z, w1 z = true -> w2 z = true) ->
      cld_epi_items_written w1 ls x = true -> cld_epi_items_written w2 ls x = true.
    Proof.
      intros w1 w2 ls; revert w1 w2; induction ls as [|it rest IH]; intros w1 w2 x Hw; cbn; [apply Hw|].
      apply IH; intro z; destruct it; cbn; try apply Hw; destruct (z =? s); try auto; apply Hw.
    Qed.

    Lemma epi_written_ge : forall w ls x, w x = true -> cld_epi_items_written w ls x = true.
    Proof.
      intros w ls; revert w; induction ls as [|it rest IH]; intros w x H; cbn; [exact H|].
      apply IH; destruct it; cbn; try exact H; destruct (x =? s); try reflexivity; exact H.
    Qed.

    Lemma epi_after_clean_mono_on : forall (P : slot_id -> Prop) (c1 c2 : slot_id -> bool) ls x,
      (forall z, P z -> c1 z = true -> c2 z = true) -> P x ->
      cld_epi_items_after_clean c1 ls x = true -> cld_epi_items_after_clean c2 ls x = true.
    Proof.
      intros P c1 c2 ls; revert c1 c2; induction ls as [|it rest IH]; intros c1 c2 x Hc Hx; cbn; [apply Hc; exact Hx|].
      apply IH; [|exact Hx]; intros z Hz; destruct it; cbn; try (apply Hc; exact Hz); try auto; destruct (z =? s); try discriminate; apply Hc; exact Hz.
    Qed.

    (** Build the abstract [cld_program] for a checked [cldkernel] and prove its trace matches [cldk_trace]. *)
    Definition cldk_program_of (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat)
        (kr : cldkernel) : cld_program :=
      mk_cld_program
        (cldk_total_tiles T kr) C
        (fun k lr => cldk_str bo tc k lr false 0 [0; 0] (cldk_init kr))
        (fun k => cldk_str bo tc k n_cons false 0 [1] (cldk_prod_pre kr))
        (fun k ft => cldk_str bo tc k n_cons false (ft * C) [1; 0; ft] (cldk_prod_tile_pre kr))
        (fun k ft pk => cldk_str bo tc k n_cons false (ft * C + pk) [1; 1; ft; pk] (cldk_prod_chunk_pre kr))
        (fun k ft pk => cldk_str bo tc k n_cons false (ft * C + pk) [1; 3; ft; pk] (cldk_prod_chunk_mid kr))
        (fun k ft pk => cldk_str bo tc k n_cons false (ft * C + pk) [1; 5; ft; pk] (cldk_prod_chunk_post kr))
        (fun k c => cldk_str bo tc k c false 0 [2] (cldk_cons_pre kr))
        (fun k c ft => cldk_str bo tc k c false (ft * C) [2; 0; ft] (cldk_cons_tile_pre kr))
        (fun k c ft ck => cldk_str bo tc k c false (ft * C + ck) [2; 1; ft; ck] (cldk_cons_chunk_pre kr))
        (fun k c ft ck => cldk_str bo tc k c false (ft * C + ck) [2; 4; ft; ck] (cldk_cons_chunk_iss kr))
        (fun k c ft ck => cldk_str bo tc k c false (ft * C + ck) [2; 5; ft; ck] (cldk_cons_chunk_mid kr))
        (fun k c ft =>
           match cldk_cons_epi kr with
           | CkEpiShared s => [CldEpiSc (cldk_str bo tc k c false 0 [2; 8; ft] s)]
           | CkEpiFlat items => lower_epi_list bo tc k c [2; 8; ft] (items c)
           | CkEpiSteps _ _ steps f_its m_its l_its =>
               let s_idx := ft mod steps in
               if s_idx =? 0 then lower_epi_list bo tc k c [2; 8; ft; 0] (f_its c)
               else if S s_idx =? steps then lower_epi_list bo tc k c [2; 8; ft; 2] (l_its c)
               else lower_epi_list bo tc k c [2; 8; ft; 1] (m_its c)
           end)
        (fun _ _ => []).

    Theorem cldk_okb_sound : forall kr,
      cldk_okb kr = true ->
      forall bo tc T C, 1 <= C ->
        cluster_wf cldk_layout (cldk_role_lists bo tc T C kr) /\
        cluster_safe (cld_st0 cldk_cp) (cldk_trace bo tc T C kr) /\
        cluster_phased_mc (cld_st0 cldk_cp) (cldk_trace bo tc T C kr) /\
        exists tr, cluster_phased_run_mc (cld_st0 cldk_cp) (cldk_trace bo tc T C kr) tr /\
          forall t r i a m, ctreach cld_threads (cldk_trace bo tc T C kr) t ->
            i < cld_threads r -> nth_error (cldk_trace bo tc T C kr r) (tm_pc t r i) = Some a ->
            lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
            match a with
            | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
            | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
            end.
    Proof.
      intros kr Hok bo tc T C HC.
      unfold cldk_okb in Hok; repeat rewrite andb_true_iff in Hok.
      destruct Hok as (((((((((((((_ & Hinit) & Hppr) & Hptp) & Hpp) & Hpm) & Htp) & Hppst) & Hcpr) & Hctp) & Hcp) & Hci) & Hcm) & Hepi).
      destruct cldk_lay_parts as (Hnc1 & Hnc2 & HR & Hm0 & Hm1 & Hnd_all & Hdisj & Hroles & Hns & Hmd & Hpp_ph & Hpf0 & HpfR & Hsd & Hbd & Hcd & Htok).
      set (P := cldk_program_of bo tc T C kr).
      (* 1. Prove cld_program_ok and cld_tiles_epi_clean *)
      assert (Hepi_all : forall k c, k < 2 -> c < n_cons ->
        cld_tiles_epi_ok cldk_cp k c (fun _ => false) (cldp_cons_tile_epi P k c) 0 (cldk_total_tiles T kr) /\
        cld_tiles_epi_clean (fun _ => true) (cldp_cons_tile_epi P k c) 0 (cldk_total_tiles T kr)).
      { intros k c Hk Hc; unfold cldk_epi_plan_okb in Hepi.
        destruct (cldk_steps kr) as [sl|] eqn:Esl; destruct (cldk_cons_epi kr) as [s_sh | items | fc lc steps f_its m_its l_its] eqn:Eep; try discriminate.
        - (* CkEpiSteps *)
          apply andb_prop in Hepi as [Hst Hepi]; apply andb_prop in Hst as [Hst_lo Hst_eq]; apply Nat.leb_le in Hst_lo; apply Nat.eqb_eq in Hst_eq.
          rewrite forallb_forall in Hepi; pose proof (Hepi c (proj2 (in_seq n_cons 0 c) ltac:(lia))) as Hec.
          destruct (cldk_epi_list_check c (fun _ => false) (fun _ => true) (f_its c)) as [[w1 cl1]|] eqn:Ef; [|discriminate].
          destruct (cldk_all_written_on c w1 && cldk_all_clean_on c cl1) eqn:Ewc1; [|discriminate]; apply andb_prop in Ewc1 as [Hw1_all Hcl1_all].
          destruct (cldk_epi_list_check c w1 (fun _ => true) (m_its c)) as [[wm clm]|] eqn:Em; [|discriminate].
          destruct (cldk_epi_list_check c w1 (fun _ => true) (l_its c)) as [[wl cll]|] eqn:El; [|discriminate].
          apply andb_prop in Hec as [_ Hec]; apply andb_prop in Hec as [Hclm_all Hcll_all].
          assert (Hrun_steps : forall t0 cnt w0 cl0,
            (t0 mod steps = 0 \/ forall x, In x (cld_carry_slots cldk_cp c) -> w1 x = true -> w0 x = true) ->
            (forall x, In x (cld_carry_slots cldk_cp c) -> cl0 x = true) ->
            cld_tiles_epi_ok cldk_cp k c w0 (cldp_cons_tile_epi P k c) t0 cnt /\
            cld_tiles_epi_clean cl0 (cldp_cons_tile_epi P k c) t0 cnt).
          { intros t0 cnt; revert t0; induction cnt as [|cnt IH]; intros t0 w0 cl0 Hw0 Hcl0; [split; exact I|].
            cbn [cld_tiles_epi_ok cld_tiles_epi_clean].
            assert (Hbody : cldp_cons_tile_epi P k c t0 =
              if (t0 mod steps) =? 0 then lower_epi_list bo tc k c [2; 8; t0; 0] (f_its c)
              else if S (t0 mod steps) =? steps then lower_epi_list bo tc k c [2; 8; t0; 2] (l_its c)
              else lower_epi_list bo tc k c [2; 8; t0; 1] (m_its c)) by (unfold P, cldk_program_of; cbn; rewrite Eep; reflexivity).
            rewrite Hbody; destruct (Nat.eqb_spec (t0 mod steps) 0) as [Hz | Hnz].
            - set (lf := lower_epi_list bo tc k c [2; 8; t0; 0] (f_its c)).
              destruct (lower_epi_list_sound bo tc k c [2; 8; t0; 0] (f_its c) (fun _ => false) (fun _ => true) w1 cl1 Hk Hc Ef) as (_ & Ho1 & Hc1 & Hw1' & Hc1'); fold lf in Ho1, Hc1, Hw1', Hc1'.
              assert (Ho_w0 : cld_epi_items_ok cldk_cp k c w0 lf)
                by (eapply epi_ok_mono with (w1 := fun _ => false); [intros x _ Hf; discriminate | exact Ho1]).
              assert (Hc_cl0 : cld_epi_items_clean cl0 lf)
                by (eapply epi_clean_mono with (c1 := fun _ => true); [exact Ho_w0 | intros x Hx _; exact (Hcl0 x Hx) | exact Hc1]).
              destruct (IH (S t0) (cld_epi_items_written w0 lf) (cld_epi_items_after_clean cl0 lf)) as [HoR HcR].
              + right; intros x Hx Hw1x; eapply epi_written_mono with (w1 := fun _ => false); [intros z Hf; discriminate | rewrite Hw1'; exact Hw1x].
              + intros x Hx.
                assert (Hc1_true : cl1 x = true) by (unfold cldk_all_clean_on in Hcl1_all; rewrite forallb_forall in Hcl1_all; exact (Hcl1_all x Hx)).
                eapply epi_after_clean_mono_on with (P := fun z => In z (cld_carry_slots cldk_cp c)) (c1 := fun _ => true);
                  [intros z Hz' _; exact (Hcl0 z Hz') | exact Hx | rewrite Hc1'; exact Hc1_true].
              + split; split; assumption.
            - assert (Hw_ge : forall x, In x (cld_carry_slots cldk_cp c) -> w1 x = true -> w0 x = true)
                by (destruct Hw0 as [Hz0 | Hw0']; [contradiction | exact Hw0']).
              destruct (Nat.eqb_spec (S (t0 mod steps)) steps) as [Hl | Hnl].
              + set (ll := lower_epi_list bo tc k c [2; 8; t0; 2] (l_its c)).
                destruct (lower_epi_list_sound bo tc k c [2; 8; t0; 2] (l_its c) w1 (fun _ => true) wl cll Hk Hc El) as (_ & HoL & HcL & _ & HcL'); fold ll in HoL, HcL, HcL'.
                assert (Ho_w0 : cld_epi_items_ok cldk_cp k c w0 ll)
                  by (eapply epi_ok_mono; [exact Hw_ge | exact HoL]).
                assert (Hc_cl0 : cld_epi_items_clean cl0 ll)
                  by (eapply epi_clean_mono with (c1 := fun _ => true); [exact Ho_w0 | intros x Hx _; exact (Hcl0 x Hx) | exact HcL]).
                destruct (IH (S t0) (cld_epi_items_written w0 ll) (cld_epi_items_after_clean cl0 ll)) as [HoR HcR].
                * right; intros x Hx Hw1x; apply epi_written_ge; exact (Hw_ge x Hx Hw1x).
                * intros x Hx; assert (Hcll_x : cll x = true) by (unfold cldk_all_clean_on in Hcll_all; rewrite forallb_forall in Hcll_all; exact (Hcll_all x Hx)).
                  eapply epi_after_clean_mono_on with (P := fun z => In z (cld_carry_slots cldk_cp c)) (c1 := fun _ => true);
                    [intros z Hz' _; exact (Hcl0 z Hz') | exact Hx | rewrite HcL'; exact Hcll_x].
                * split; split; assumption.
              + set (lm := lower_epi_list bo tc k c [2; 8; t0; 1] (m_its c)).
                destruct (lower_epi_list_sound bo tc k c [2; 8; t0; 1] (m_its c) w1 (fun _ => true) wm clm Hk Hc Em) as (_ & HoM & HcM & _ & HcM'); fold lm in HoM, HcM, HcM'.
                assert (Ho_w0 : cld_epi_items_ok cldk_cp k c w0 lm)
                  by (eapply epi_ok_mono; [exact Hw_ge | exact HoM]).
                assert (Hc_cl0 : cld_epi_items_clean cl0 lm)
                  by (eapply epi_clean_mono with (c1 := fun _ => true); [exact Ho_w0 | intros x Hx _; exact (Hcl0 x Hx) | exact HcM]).
                destruct (IH (S t0) (cld_epi_items_written w0 lm) (cld_epi_items_after_clean cl0 lm)) as [HoR HcR].
                * right; intros x Hx Hw1x; apply epi_written_ge; exact (Hw_ge x Hx Hw1x).
                * intros x Hx; assert (Hclm_x : clm x = true) by (unfold cldk_all_clean_on in Hclm_all; rewrite forallb_forall in Hclm_all; exact (Hclm_all x Hx)).
                  eapply epi_after_clean_mono_on with (P := fun z => In z (cld_carry_slots cldk_cp c)) (c1 := fun _ => true);
                    [intros z Hz' _; exact (Hcl0 z Hz') | exact Hx | rewrite HcM'; exact Hclm_x].
                * split; split; assumption. }
          apply Hrun_steps; [left; rewrite Nat.Div0.mod_0_l; reflexivity | intros; reflexivity].
        - (* CkEpiShared *)
          assert (Hrun_sh : forall t0 cnt w0 cl0,
            (forall x, In x (cld_carry_slots cldk_cp c) -> cl0 x = true) ->
            cld_tiles_epi_ok cldk_cp k c w0 (cldp_cons_tile_epi P k c) t0 cnt /\
            cld_tiles_epi_clean cl0 (cldp_cons_tile_epi P k c) t0 cnt).
          { intros t0 cnt; revert t0; induction cnt as [|cnt IH]; intros t0 w0 cl0 Hcl0; [split; exact I|].
            cbn [cld_tiles_epi_ok cld_tiles_epi_clean].
            assert (Hbody : cldp_cons_tile_epi P k c t0 = [CldEpiSc (cldk_str bo tc k c false 0 [2; 8; t0] s_sh)])
              by (unfold P, cldk_program_of; cbn; rewrite Eep; reflexivity).
            rewrite Hbody; cbn [cld_epi_items_ok cld_epi_items_clean cld_epi_items_written cld_epi_items_after_clean].
            destruct (IH (S t0) w0 cl0 Hcl0) as [HoR HcR].
            split; [split; [split; [exact (cldk_sc_sh_ok k c bo tc false 0 [2; 8; t0] s_sh Hk ltac:(unfold cldk_n_roles_cta; lia) Hepi) | exact I] | exact HoR]
                   | split; [split; [exact I | exact I] | exact HcR]]. }
          apply Hrun_sh; intros; reflexivity.
        - (* CkEpiFlat *)
          rewrite forallb_forall in Hepi; pose proof (Hepi c (proj2 (in_seq n_cons 0 c) ltac:(lia))) as Hec.
          destruct (cldk_epi_list_check c (fun _ => false) (fun _ => true) (items c)) as [[wf clf]|] eqn:Ef; [|discriminate].
          assert (Hrun_flat : forall t0 cnt w0 cl0,
            (forall x, In x (cld_carry_slots cldk_cp c) -> cl0 x = true) ->
            cld_tiles_epi_ok cldk_cp k c w0 (cldp_cons_tile_epi P k c) t0 cnt /\
            cld_tiles_epi_clean cl0 (cldp_cons_tile_epi P k c) t0 cnt).
          { intros t0 cnt; revert t0; induction cnt as [|cnt IH]; intros t0 w0 cl0 Hcl0; [split; exact I|].
            cbn [cld_tiles_epi_ok cld_tiles_epi_clean].
            assert (Hbody : cldp_cons_tile_epi P k c t0 = lower_epi_list bo tc k c [2; 8; t0] (items c)) by (unfold P, cldk_program_of; cbn; rewrite Eep; reflexivity).
            rewrite Hbody; set (lf := lower_epi_list bo tc k c [2; 8; t0] (items c)).
            destruct (lower_epi_list_sound bo tc k c [2; 8; t0] (items c) (fun _ => false) (fun _ => true) wf clf Hk Hc Ef) as (_ & HoF & HcF & _ & HcF'); fold lf in HoF, HcF, HcF'.
            assert (Ho_w0 : cld_epi_items_ok cldk_cp k c w0 lf)
              by (eapply epi_ok_mono with (w1 := fun _ => false); [intros x _ Hf; discriminate | exact HoF]).
            assert (Hc_cl0 : cld_epi_items_clean cl0 lf)
              by (eapply epi_clean_mono with (c1 := fun _ => true); [exact Ho_w0 | intros x Hx _; exact (Hcl0 x Hx) | exact HcF]).
            destruct (IH (S t0) (cld_epi_items_written w0 lf) (cld_epi_items_after_clean cl0 lf)) as [HoR HcR].
            - intros x Hx; assert (Hclf_x : clf x = true) by (unfold cldk_all_clean_on in Hec; rewrite forallb_forall in Hec; exact (Hec x Hx)).
              eapply epi_after_clean_mono_on with (P := fun z => In z (cld_carry_slots cldk_cp c)) (c1 := fun _ => true);
                [intros z Hz' _; exact (Hcl0 z Hz') | exact Hx | rewrite HcF'; exact Hclf_x].
            - split; split; assumption. }
          apply Hrun_flat; intros; reflexivity. }
      assert (Hpok : cld_program_ok cldk_cp P).
      { constructor; cbn [cldp_T cldp_C cldp_init_sc cldp_prod_pre cldp_prod_tile_pre cldp_prod_chunk_pre
                          cldp_prod_chunk_mid cldp_prod_chunk_post cldp_cons_pre cldp_cons_tile_pre
                          cldp_cons_chunk_pre cldp_cons_chunk_iss cldp_cons_chunk_mid cldp_tail_post P cldk_program_of];
          try exact HC.
        - intros k lr Hk Hlr; exact (cldk_sc_sh_ok k lr bo tc false 0 [0; 0] _ Hk Hlr Hinit).
        - intros k Hk; exact (cldk_sc_sh_ok k n_cons bo tc false 0 [1] _ Hk ltac:(lia) Hppr).
        - intros k t Hk Ht; exact (cldk_sc_sh_ok k n_cons bo tc false (t * C) [1; 0; t] _ Hk ltac:(lia) Hptp).
        - intros k t ck Hk Ht Hck; exact (cldk_sc_sh_ok k n_cons bo tc false (t * C + ck) [1; 1; t; ck] _ Hk ltac:(lia) Hpp).
        - intros k t ck Hk Ht Hck; exact (cldk_sc_sh_ok k n_cons bo tc false (t * C + ck) [1; 3; t; ck] _ Hk ltac:(lia) Hpm).
        - intros k t ck Hk Ht Hck; exact (cldk_sc_sh_ok k n_cons bo tc false (t * C + ck) [1; 5; t; ck] _ Hk ltac:(lia) Hppst).
        - intros k c Hk Hc; exact (cldk_sc_sh_ok k c bo tc false 0 [2] _ Hk ltac:(cbn [cld_n_cons cldk_cp] in Hc; unfold cldk_n_roles_cta; lia) Hcpr).
        - intros k c t Hk Hc Ht; exact (cldk_sc_sh_ok k c bo tc false (t * C) [2; 0; t] _ Hk ltac:(cbn [cld_n_cons cldk_cp] in Hc; unfold cldk_n_roles_cta; lia) Hctp).
        - intros k c t ck Hk Hc Ht Hck; exact (cldk_scx_sh_ok k c bo tc false (t * C + ck) [2; 1; t; ck] _ Hk ltac:(cbn [cld_n_cons cldk_cp] in Hc; unfold cldk_n_roles_cta; lia) Hcp).
        - intros k c t ck Hk Hc Ht Hck; exact (cldk_iss_sh_ok k c bo tc (t * C + ck) [2; 4; t; ck] _ Hk Hc Hci).
        - intros k c t ck Hk Hc Ht Hck; exact (cldk_scx_sh_ok k c bo tc false (t * C + ck) [2; 5; t; ck] _ Hk ltac:(cbn [cld_n_cons cldk_cp] in Hc; unfold cldk_n_roles_cta; lia) Hcm).
        - intros k c Hk Hc; exact (proj1 (Hepi_all k c Hk Hc)).
        - intros k lr _ _; reflexivity. }
      (* 2. Prove cldk_role_lists = cld_role_lists cldk_cp P *)
      assert (Hlists_eq : cldk_role_lists bo tc T C kr = cld_role_lists cldk_cp P).
      { unfold cldk_role_lists, cld_role_lists, cld_n_roles_cta; cbn [cld_n_cons cldk_cp];
        fold cldk_n_roles_cta; apply map_ext_in; intros r Hr; apply in_seq in Hr.
        set (k := r / cldk_n_roles_cta); set (lr := r mod cldk_n_roles_cta).
        assert (Hk : k < 2) by (unfold k, cldk_n_roles_cta in *; apply Nat.Div0.div_lt_upper_bound; lia).
        assert (Hlr : lr < cldk_n_roles_cta) by (unfold lr, cldk_n_roles_cta in *; apply Nat.mod_upper_bound; lia).
        unfold cldk_role_list, cld_role_list, cld_role_init, cld_role_body; cbn [cld_n_cons cldk_cp cldp_tail_post P cldk_program_of].
        rewrite app_nil_r, <- !app_assoc; f_equal; f_equal; f_equal; f_equal.
        destruct (Nat.ltb_spec lr n_cons) as [Hlc | Hge].
        - (* Consumer lr = c *)
          unfold cld_cons_body; cbn [cldp_cons_pre cldp_T P cldk_program_of]; f_equal; f_equal.
          apply flat_map_ext; intro ft; unfold cldk_cons_tile_trace; cbn [cldp_cons_tile_pre cldp_C P cldk_program_of].
          f_equal.
          rewrite !app_assoc; f_equal.
          + set (g_end := ft * C + C).
            set (s_last := (g_end + R - 1) mod R).
            assert (Harr_last : cldk_str bo tc k lr false g_end [2; 7; ft]
              (AsyncNvvm (NvvmMbarArriveStage (cldk_last_tok kr) (mk_mbar_ref R) (R - 1) None)) =
              [ActMbarArrive (cld_role cldk_cp k lr) (cld_mempty cldk_cp k s_last) 1 false]).
            { unfold cldk_str; cbn [stmt_trace lower_nvvm_op map acc_mbar_index cldk_cfg ring_spec_cfg].
              unfold mk_mbar_ref, rs_mbar_index, cldk_sh; cbn [mr_id sh_act].
              rewrite Hmd; replace (g_end + (R - 1)) with (g_end + R - 1) by lia.
              unfold s_last, cld_role, cld_mempty, cld_n_roles_cta, cld_n_mbars_cta, sr, sm, cldk_n_roles_cta, cldk_n_mbars_cta, cldk_cp;
                rewrite Nat.add_assoc; reflexivity. }
            rewrite Harr_last.
            assert (Hs_last_eq : s_last = (ft * C + (C - 1)) mod R).
            { unfold s_last, g_end; replace (ft * C + C + R - 1) with ((ft * C + (C - 1)) + 1 * R) by lia;
                rewrite Nat.Div0.mod_add; reflexivity. }
            assert (Hfm_tail : forall (f : nat -> list epoch_action) (tail : list epoch_action),
              flat_map f (seq 0 C) ++ tail =
              flat_map (fun ck => f ck ++ if ck =? C - 1 then tail else []) (seq 0 C)).
            { intros f tail;
              assert (Hseq : seq 0 C = seq 0 (C - 1) ++ [C - 1])
                by (destruct C as [|C']; [lia | cbn [Nat.sub]; rewrite Nat.sub_0_r, seq_S; reflexivity]).
              rewrite Hseq, !flat_map_app; cbn [flat_map app]; rewrite Nat.eqb_refl, !app_nil_r, <- app_assoc; f_equal.
              rewrite !flat_map_concat_map; f_equal; apply map_ext_in; intros ck Hck; apply in_seq in Hck;
                destruct (Nat.eqb_spec ck (C - 1)); [lia | rewrite app_nil_r; reflexivity]. }
            rewrite <- !app_assoc; rewrite Hfm_tail; rewrite !flat_map_concat_map; f_equal; apply map_ext_in; intros ck Hck; apply in_seq in Hck.
            unfold cld_cons_chunk_acts; cbn [cldp_cons_chunk_pre cldp_cons_chunk_iss cldp_cons_chunk_mid cldp_C cld_R cldk_cp P cldk_program_of].
            set (g := ft * C + ck); set (s := g mod R).
            assert (Htw : cldk_str bo tc k lr false g [2; 2; ft; ck]
              (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (cldk_cons_par kr) (cldk_ticks kr))) =
              [ActMbarTryWait (cld_role cldk_cp k lr) (cld_mfull cldk_cp k s) (Nat.odd (g / R)) false]).
            { unfold cldk_str; cbn [stmt_trace lower_nvvm_op map acc_mbar_index acc_mbar_parity cldk_cfg ring_spec_cfg].
              unfold mk_mbar_ref, rs_mbar_index, rs_parity, cldk_sh; rewrite Hpp_ph; cbn [mr_id sh_act].
              rewrite Hmd, Hpf0, xorb_false_l; cbn [Nat.add].
              unfold cld_role, cld_mfull, cld_n_roles_cta, cld_n_mbars_cta, sr, sm, cldk_n_roles_cta, cldk_n_mbars_cta, cldk_cp; reflexivity. }
            assert (Harr_prev : cldk_str bo tc k lr false g [2; 6; ft; ck]
              (AsyncNvvm (NvvmMbarArriveStage (cldk_prev_tok kr) (mk_mbar_ref R) (R - 1) None)) =
              [ActMbarArrive (cld_role cldk_cp k lr) (cld_mempty cldk_cp k ((g + R - 1) mod R)) 1 false]).
            { unfold cldk_str; cbn [stmt_trace lower_nvvm_op map acc_mbar_index cldk_cfg ring_spec_cfg].
              unfold mk_mbar_ref, rs_mbar_index, cldk_sh; cbn [mr_id sh_act].
              rewrite Hmd; replace (g + (R - 1)) with (g + R - 1) by lia.
              unfold cld_role, cld_mempty, cld_n_roles_cta, cld_n_mbars_cta, sr, sm, cldk_n_roles_cta, cldk_n_mbars_cta, cldk_cp;
                rewrite Nat.add_assoc; reflexivity. }
            rewrite Htw, Harr_prev; unfold cld_cons_release_acts; cbn [cld_R cldk_cp].
            destruct (Nat.eqb_spec ck 0) as [Hck0 | Hcknz].
            * destruct (Nat.eqb_spec ck (C - 1)) as [Hckl | _];
                [rewrite Hs_last_eq; subst s g; rewrite Hckl |]; cbn [negb app]; rewrite ?app_nil_r;
                repeat (rewrite <- app_assoc || cbn [app]); reflexivity.
            * assert (Hg_prev : (g + R - 1) mod R = (g - 1) mod R).
              { replace (g + R - 1) with ((g - 1) + 1 * R) by (unfold g; lia).
                rewrite Nat.Div0.mod_add; reflexivity. }
              rewrite Hg_prev; destruct (Nat.eqb_spec ck (C - 1)) as [Hckl | _];
                [rewrite Hs_last_eq; subst s g; rewrite Hckl |]; cbn [negb app]; rewrite ?app_nil_r;
                repeat (rewrite <- app_assoc || cbn [app]); reflexivity.
          + (* Epilogue trace = flat_map cld_epi_item_acts *)
            unfold cldk_epi_for_tile; cbn [cldp_cons_tile_epi P cldk_program_of].
            unfold cldk_epi_plan_okb in Hepi; destruct (cldk_steps kr) as [sl|]; destruct (cldk_cons_epi kr) as [s_sh | items | fc lc steps f_its m_its l_its]; try discriminate.
            * apply andb_prop in Hepi as [_ Hepi]; rewrite forallb_forall in Hepi; pose proof (Hepi lr (proj2 (in_seq n_cons 0 lr) ltac:(lia))) as Hec.
              destruct (cldk_epi_list_check lr (fun _ => false) (fun _ => true) (f_its lr)) as [[w1 cl1]|] eqn:Ef; [|discriminate].
              destruct (cldk_all_written_on lr w1 && cldk_all_clean_on lr cl1); [|discriminate].
              destruct (cldk_epi_list_check lr w1 (fun _ => true) (m_its lr)) as [[wm clm]|] eqn:Em; [|discriminate].
              destruct (cldk_epi_list_check lr w1 (fun _ => true) (l_its lr)) as [[wl cll]|] eqn:El; [|discriminate].
              destruct (ft mod steps =? 0); [exact (proj1 (lower_epi_list_sound bo tc k lr [2; 8; ft; 0] _ _ _ _ _ Hk Hlc Ef))|];
                destruct (S (ft mod steps) =? steps);
                [exact (proj1 (lower_epi_list_sound bo tc k lr [2; 8; ft; 2] _ _ _ _ _ Hk Hlc El))
                |exact (proj1 (lower_epi_list_sound bo tc k lr [2; 8; ft; 1] _ _ _ _ _ Hk Hlc Em))].
            * cbn [flat_map cld_epi_item_acts]; rewrite app_nil_r; reflexivity.
            * rewrite forallb_forall in Hepi; pose proof (Hepi lr (proj2 (in_seq n_cons 0 lr) ltac:(lia))) as Hec.
              destruct (cldk_epi_list_check lr (fun _ => false) (fun _ => true) (items lr)) as [[wf clf]|] eqn:Ef; [|discriminate].
              exact (proj1 (lower_epi_list_sound bo tc k lr [2; 8; ft] _ _ _ _ _ Hk Hlc Ef)).
        - (* Producer lr = n_cons *)
          unfold cld_prod_body; cbn [cldp_prod_pre cldp_T P cldk_program_of]; f_equal; f_equal.
          apply flat_map_ext; intro ft; unfold cldk_prod_tile_trace; cbn [cldp_prod_tile_pre cldp_C P cldk_program_of]; f_equal.
          apply flat_map_ext; intro pk; unfold cld_prod_chunk_acts; cbn [cldp_prod_chunk_pre cldp_prod_chunk_mid cldp_prod_chunk_post cldp_C cld_R cldk_cp P cldk_program_of].
          set (g := ft * C + pk); set (s := g mod R).
          assert (Htw : cldk_str bo tc k n_cons true g [1; 2; ft; pk]
            (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (cldk_prod_par kr) (cldk_ticks kr))) =
            [ActMbarTryWait (cld_prod cldk_cp k) (cld_mempty cldk_cp k s) (negb (Nat.odd (g / R))) true]).
          { unfold cldk_str; cbn [stmt_trace lower_nvvm_op map acc_mbar_index acc_mbar_parity cldk_cfg ring_spec_cfg].
            unfold mk_mbar_ref, rs_mbar_index, rs_parity, cldk_sh; rewrite Hpp_ph; cbn [mr_id sh_act].
            rewrite Hmd, HpfR, xorb_true_l.
            unfold cld_prod, cld_role, cld_mempty, cld_n_roles_cta, cld_n_mbars_cta, sr, sm, cldk_n_roles_cta, cldk_n_mbars_cta, cldk_cp;
              rewrite Nat.add_assoc; reflexivity. }
          assert (Hexp : cldk_str bo tc k n_cons true g [1; 4; ft; pk]
            (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (cldk_tx_ssa kr) (cldk_tx_bytes kr))) =
            [ActMbarExpectTx (cld_prod cldk_cp k) (cld_mfull cldk_cp k s) (cld_total_legs cldk_cp k s) true]).
          { unfold cldk_str; cbn [stmt_trace lower_nvvm_op map acc_mbar_index acc_mbar_tokens cldk_cfg ring_spec_cfg].
            unfold mk_mbar_ref, rs_mbar_index, cldk_sh; cbn [mr_id sh_act].
            rewrite Hmd; cbn [Nat.add].
            rewrite (Htok (g mod R) (Nat.mod_upper_bound g R ltac:(lia))).
            unfold cld_total_legs, cld_prod, cld_role, cld_mfull, cld_n_roles_cta, cld_n_mbars_cta, sr, sm, cldk_n_roles_cta, cldk_n_mbars_cta, cldk_cp;
              cbn [cld_local_slots cld_mc_slots]; rewrite !length_map; reflexivity. }
          rewrite Htw, Hexp, (cldk_tma_plan_eq k g _ Hk Htp); cbn [app]; repeat rewrite <- app_assoc; reflexivity. }
      (* 3. Transfer cld_program_sound via Hlists_eq *)
      pose proof (cld_program_sound cldk_cp P cldk_cp_wf Hpok (fun k c Hk Hc => proj2 (Hepi_all k c Hk Hc))) as Hsnd.
      unfold cldk_trace, cldk_layout; rewrite Hlists_eq; exact Hsnd.
    Qed.

    (** Full gate combining [cldk_okb] with [cluster_cfg_consistent] + [AsyncKernelExt] checks. *)
    Definition cldk_gate (mask_ssa : string) (peer_legs peer_bytes : mbar_id -> nat)
        (uc : list string) (sig : list (string * string)) (plan : smem_plan) (kr : cldkernel) : bool :=
      let prog := cldk_prog n_cons R kr in
      let fp := ext_flatten prog in
      let vp := ext_erase fp in
      let cs := cldk_cs mask_ssa peer_legs peer_bytes in
      cldk_okb kr &&
      stmt_prims_okb prog && stmt_local_ifs_ok prog &&
      stmt_elected_ok false fp &&
      cluster_cfg_consistent cs (fun _ => 128) uc vp &&
      ext_names_fastb rs sig vp prog && ext_sig_fastb rs sig vp prog &&
      ext_plan_okb rs plan vp && ext_accs_okb prog.

    Theorem cldk_gate_sound : forall mask_ssa peer_legs peer_bytes uc sig plan kr,
      cldk_gate mask_ssa peer_legs peer_bytes uc sig plan kr = true ->
      forall bo tc T C, 1 <= C ->
        cluster_wf cldk_layout (cldk_role_lists bo tc T C kr) /\
        cluster_safe (cld_st0 cldk_cp) (cldk_trace bo tc T C kr) /\
        cluster_phased_mc (cld_st0 cldk_cp) (cldk_trace bo tc T C kr) /\
        exists tr, cluster_phased_run_mc (cld_st0 cldk_cp) (cldk_trace bo tc T C kr) tr /\
          forall t r i a m, ctreach cld_threads (cldk_trace bo tc T C kr) t ->
            i < cld_threads r -> nth_error (cldk_trace bo tc T C kr r) (tm_pc t r i) = Some a ->
            lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
            match a with
            | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
            | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
            end.
    Proof.
      intros mask_ssa peer_legs peer_bytes uc sig plan kr Hg bo tc T C HC.
      unfold cldk_gate in Hg; do 8 (apply andb_prop in Hg as [Hg _]).
      exact (cldk_okb_sound kr Hg bo tc T C HC).
    Qed.
  End Sound.
End CldkCheck.
