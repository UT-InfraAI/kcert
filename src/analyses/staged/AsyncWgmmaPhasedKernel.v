(** * Multi-role producer/consumer phased [wgmma] composite kernel as statements (KCert #1706 Wave 3, Reviews 038/040/041)

    Reusable S3 statement-level composite kernel ADT and decidable gate on top of
    [PhasedKnow.pc_program_sound]:
    - [n_cons >= 1] consumer warpgroups at roles [0 .. n_cons - 1] (128 threads each, satisfying [role_wg_okb]);
    - 1 TMA producer role at role [n_cons] with any positive warp-aligned [prod_threads] (32, 64, 128);
    - [R >= 2] ring stages with [m_full s = s] and [m_empty s = R + s];
    - Supports both SS mode ([read_mode = false]) and Option A RS generic-read mode ([read_mode = true],
      emitting [NvvmFenceProxyAsync "cta"] after generic shared reads and before [wgmma.fence.aligned]);
    - Persistent tile loop carrying linear generation counters ([LaCounter]) across tiles, rolled inner
      K-chunk loop with pipelined [wait_group 1] + [NvvmMbarArriveStage] on previous stage [(g - 1) mod R]
      and tile-end drain [wait_group 0] + [NvvmMbarArrive] on current stage [g mod R], plus optional
      trailing full-CTA barrier (producer drain, Review 040);
    - [pck_gate_sound]: for every branch oracle [bo], tile count [T], and positive chunk count [C >= 1],
      a gate-checked kernel's multi-role trace is [bridge_safe] AND [thread_phased]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel
  PhasedRingDef PhasedKnow.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** Pointwise extensionality for [bridge_safe] and [thread_phased] (axiom-free) *)

Section ProgsExt.
  Lemma bridge_ready_ext : forall st p1 p2 a p1',
    (forall r, p1 r = p2 r) ->
    bridge_ready st p1 a p1' ->
    exists p2', bridge_ready st p2 a p2' /\ forall r, p1' r = p2' r.
  Proof.
    intros st p1 p2 a p1' Hext Hrd.
    inversion Hrd; subst.
    - exists (set_prog p2 r rest). split.
      + eapply ReadyRole; [rewrite <- Hext; exact H | exact H0].
      + intros q. unfold set_prog. destruct (Nat.eqb q r); [reflexivity | apply Hext].
    - exists (pass_barrier p2 ps). split.
      + eapply ReadyBar; [exact H | intros r Hr; destruct (H0 r Hr) as [rest Hrest]; exists rest; rewrite <- Hext; exact Hrest].
      + intros q. unfold pass_barrier. destruct (nat_in_list q ps); [rewrite Hext; reflexivity | apply Hext].
    - exists (pass_barrier p2 ps). split.
      + eapply ReadyCluster; [exact H | intros r Hr; destruct (H0 r Hr) as [rest Hrest]; exists rest; rewrite <- Hext; exact Hrest].
      + intros q. unfold pass_barrier. destruct (nat_in_list q ps); [rewrite Hext; reflexivity | apply Hext].
    - exists p2. split; [eapply ReadyTma; eassumption | exact Hext].
  Qed.

  Lemma bridge_sched_ext : forall st0 p1 acts st p1',
    bridge_sched st0 p1 acts st p1' ->
    forall p2, (forall r, p1 r = p2 r) ->
    exists p2', bridge_sched st0 p2 acts st p2' /\ forall r, p1' r = p2' r.
  Proof.
    induction 1 as [st p | st p a st1 p1 acts st2 p2 Hrd Hst Hsc IH]; intros q Hext.
    - exists q. split; [constructor | exact Hext].
    - destruct (bridge_ready_ext _ _ _ _ _ Hext Hrd) as [q1 [Hrd' Hext1]].
      destruct (IH q1 Hext1) as [q2 [Hsc' Hext2]].
      exists q2. split; [econstructor; eassumption | exact Hext2].
  Qed.

  Lemma bridge_safe_ext : forall st0 p1 p2,
    (forall r, p1 r = p2 r) -> bridge_safe st0 p1 -> bridge_safe st0 p2.
  Proof.
    intros st0 p1 p2 Hext Hsafe acts st q a q' Hsc Hrd.
    assert (Hsym : forall r, p2 r = p1 r) by (intro r; symmetry; apply Hext).
    destruct (bridge_sched_ext _ _ _ _ _ Hsc p1 Hsym) as [p1' [Hsc1 Hext1]].
    destruct (bridge_ready_ext _ _ _ _ _ Hext1 Hrd) as [p1'' [Hrd1 _]].
    exact (Hsafe acts st p1' a p1'' Hsc1 Hrd1).
  Qed.

  Lemma know_sched_ext : forall st0 ks p1 tr st p1',
    know_sched st0 ks p1 tr st p1' ->
    forall p2, (forall r, p1 r = p2 r) ->
    exists p2', know_sched st0 ks p2 tr st p2' /\ forall r, p1' r = p2' r.
  Proof.
    induction 1 as [st ks p | st ks p a st1 p1 tr st2 p2 Hrd Hst Hnm Hks IH]; intros q Hext.
    - exists q. split; [constructor | exact Hext].
    - destruct (bridge_ready_ext _ _ _ _ _ Hext Hrd) as [q1 [Hrd' Hext1]].
      destruct (IH q1 Hext1) as [q2 [Hks' Hext2]].
      exists q2. split; [econstructor; eassumption | exact Hext2].
  Qed.

  Lemma thread_phased_ext : forall st0 p1 p2,
    (forall r, p1 r = p2 r) -> thread_phased st0 p1 -> thread_phased st0 p2.
  Proof.
    intros st0 p1 p2 Hext [tr [st' [p1' [Hks [Hnil Hq]]]]].
    destruct (know_sched_ext _ _ _ _ _ _ Hks p2 Hext) as [p2' [Hks' Hext']].
    exists tr, st', p2'. split; [exact Hks'|]. split; [intro r; rewrite <- Hext'; apply Hnil | exact Hq].
  Qed.
End ProgsExt.

(** ** Multi-role phased kernel ADT *)

Record pckernel : Type := mk_pckernel {
  pck_init : async_mlir_stmt;
  pck_init_lead : string;
  pck_init_one : string;
  pck_init_cons : string;
  pck_is_cons : string;
  pck_prod_lead : string;
  pck_prod_regs : nat;
  pck_cons_regs : nat;
  pck_ctiv : string;
  pck_ptiv : string;
  pck_tlo : string;
  pck_tup : string;
  pck_tst : string;
  pck_ctg : string;
  pck_cg : string;
  pck_ptg : string;
  pck_pg : string;
  pck_pk : string;
  pck_ck : string;
  pck_chunks : string;
  pck_ticks : string;
  pck_prod_par : string;
  pck_cons_par : string;
  pck_prev_tok : string;
  pck_last_tok : string;
  pck_tx_ssa : string;
  pck_tx_bytes : nat;
  pck_prod_pre : async_mlir_stmt;
  pck_prod_tile_pre : async_mlir_stmt;
  pck_prod_chunk_pre : async_mlir_stmt;
  pck_prod_chunk_mid : async_mlir_stmt;
  pck_prod_tmas : list nvvm_op;
  pck_prod_chunk_post : async_mlir_stmt;
  pck_cons_pre : async_mlir_stmt;
  pck_cons_tile_pre : async_mlir_stmt;
  pck_cons_accs : list loop_arg;
  pck_cons_chunk_pre : async_mlir_stmt;
  pck_cons_chunk_rd : async_mlir_stmt;
  pck_cons_chunk_iss : async_mlir_stmt;
  pck_cons_chunk_mid : async_mlir_stmt;
  pck_pending_cond : string;
  pck_last_cond : string;
  pck_cons_tile_epi : async_mlir_stmt;
  pck_tail_pre : async_mlir_stmt;
  pck_tail_post : async_mlir_stmt
}.

Section PckStmt.
  Variables n_cons R : nat.
  Variables read_mode trailing_bar : bool.

  Definition pck_mbar_inits (k : pckernel) : async_mlir_stmt :=
    AsyncRoleIf (pck_init_lead k) [n_cons] true
      (AsyncSeq
         (async_seq (flat_map (fun s =>
            [AsyncNvvm (NvvmMbarInit (mk_mbar_ref s) (pck_init_one k) 1);
             AsyncNvvm (NvvmMbarInit (mk_mbar_ref (R + s)) (pck_init_cons k) (128 * n_cons))]) (seq 0 R)))
         (AsyncNvvm NvvmFenceMbarInit))
      None.

  Definition pck_prod_inner (k : pckernel) : async_mlir_stmt :=
    AsyncSeq (pck_prod_chunk_pre k)
      (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (pck_prod_par k) (pck_ticks k)))
        (AsyncSeq (pck_prod_chunk_mid k)
          (AsyncSeq
            (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (pck_tx_ssa k) (pck_tx_bytes k)))
                      (async_seq (map AsyncNvvm (pck_prod_tmas k))))
            (pck_prod_chunk_post k)))).

  Definition pck_cons_inner (k : pckernel) : async_mlir_stmt :=
    AsyncSeq (pck_cons_chunk_pre k)
      (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (pck_cons_par k) (pck_ticks k)))
        (AsyncSeq (pck_cons_chunk_rd k)
          (AsyncSeq (AsyncNvvm NvvmWgmmaFenceAligned)
            (AsyncSeq (pck_cons_chunk_iss k)
              (AsyncSeq (AsyncNvvm NvvmWgmmaCommitGroup)
                (AsyncSeq (if read_mode then AsyncNvvm (NvvmFenceProxyAsync "cta"%string) else AsyncSkip)
                  (AsyncSeq (pck_cons_chunk_mid k)
                    (AsyncBranchIf (pck_pending_cond k)
                       (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 1))
                                 (AsyncNvvm (NvvmMbarArriveStage (pck_prev_tok k) (mk_mbar_ref R) (R - 1) None)))
                       None)))))))).

  Definition pck_prod_arm (tlo tst : string) (k : pckernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (pck_prod_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "decrease"%string (pck_prod_regs k)))
      (AsyncSeq (pck_prod_pre k)
        (AsyncRoleIf (pck_prod_lead k) [n_cons] true
          (AsyncFor (pck_ptiv k) tlo (pck_tup k) tst [LaCounter (pck_ptg k) "%c0"%string]
            (AsyncSeq (pck_prod_tile_pre k)
              (AsyncSeq (AsyncFor (pck_pk k) "%c0"%string (pck_chunks k) "%c1"%string
                           [LaCounter (pck_pg k) (pck_ptg k)] (pck_prod_inner k))
                        AsyncSkip)))
          None)).

  Definition pck_cons_arm (tlo tst : string) (k : pckernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (pck_cons_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "increase"%string (pck_cons_regs k)))
      (AsyncSeq (pck_cons_pre k)
        (AsyncFor (pck_ctiv k) tlo (pck_tup k) tst [LaCounter (pck_ctg k) "%c0"%string]
          (AsyncSeq (pck_cons_tile_pre k)
            (AsyncSeq (AsyncFor (pck_ck k) "%c0"%string (pck_chunks k) "%c1"%string
                         (LaCounter (pck_cg k) (pck_ctg k) :: pck_cons_accs k) (pck_cons_inner k))
                      (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 0))
                        (AsyncSeq (AsyncNvvm (NvvmMbarArriveStage (pck_last_tok k) (mk_mbar_ref R) (R - 1) None))
                                  (pck_cons_tile_epi k))))))).

  Definition pck_body_with (tlo tst : string) (k : pckernel) : async_mlir_stmt :=
    AsyncSeq (pck_init k)
      (AsyncSeq (pck_mbar_inits k)
        (AsyncSeq (AsyncBarrier 0%N)
          (AsyncSeq (AsyncRoleIf (pck_is_cons k) (seq 0 n_cons) false
                       (pck_cons_arm tlo tst k) (Some (pck_prod_arm tlo tst k)))
            (AsyncSeq (pck_tail_pre k)
              (AsyncSeq (if trailing_bar then AsyncBarrier 0%N else AsyncSkip)
                        (pck_tail_post k)))))).

  Definition pck_print_prog (k : pckernel) : async_mlir_stmt := pck_body_with (pck_tlo k) (pck_tst k) k.
  Definition pck_prog (k : pckernel) : async_mlir_stmt := pck_body_with "%c0"%string "%c1"%string k.
End PckStmt.

(** ** Decidable shapes, ring layout, and multi-role trace projection *)

Section PckCheck.
  Variable rs : ring_spec.
  Variables n_cons prod_threads R : nat.
  Variables read_mode trailing_bar : bool.
  Variable ob : list nat.
  Variable AR : list reg_id.

  Notation base := (rs_slot_base rs).
  Definition pck_threads : role_id -> nat := fun r => if r <? n_cons then 128 else prod_threads.
  Definition pck_cfg : async_check_cfg := ring_spec_cfg rs.

  Definition pck_rp : pc_ring_params :=
    mk_pc_ring_params
      n_cons prod_threads R
      (S (list_max (map (fun b => base b + R - 1) ob)))
      (fun s => map (fun b => base b + s) ob)
      n_cons AR read_mode trailing_bar
      (fun _ => None) (fun _ => []) false (fun _ => []).

  Definition pck_lay_okb : bool :=
    (1 <=? n_cons) &&
    (0 <? prod_threads) && Nat.eqb (prod_threads mod 32) 0 &&
    (2 <=? R) &&
    negb (match ob with [] => true | _ => false end) && nodupb ob &&
    nat_list_eqb (rs_roles rs) (seq 0 (S n_cons)) &&
    Nat.eqb (rs_num_stages rs) R &&
    Nat.eqb (rs_mbar_depth rs) R &&
    rs_parity_phased rs &&
    negb (rs_parity_flip rs 0) && rs_parity_flip rs R &&
    forallb (fun s => Nat.eqb (rs_tokens rs s) (length ob)) (seq 0 R) &&
    forallb (fun b => Nat.eqb (rs_slot_depth rs b) R) ob &&
    forallb (fun a => forallb (fun b =>
      Nat.eqb a b || Nat.leb (base a + R) (base b) || Nat.leb (base b + R) (base a)) ob) ob.

  (** Registers touched by a statement, for ensuring scalar work does not touch [AR]. *)
  Fixpoint pck_regs (s : async_mlir_stmt) : list nat :=
    match s with
    | AsyncPrim pr => map fst (primitive_operands pr) ++ map fst (primitive_results pr)
    | AsyncNvvm (NvvmMmaSyncU _ dsts a b c _ _) => (a ++ b ++ c) ++ dsts
    | AsyncNvvm (NvvmGlobalPtr dst mref _ _ off) => [mref; off; dst]
    | AsyncNvvm (NvvmTmapPtr dst mref) => [mref; dst]
    | AsyncNvvm (NvvmGlobalVecStore _ vals mref _ _ ix _) => vals ++ [mref; ix]
    | AsyncNvvm (NvvmSmemDescSw128 dst _ off _) => [off; dst]
    | AsyncNvvm (NvvmSmemLoadVec2At _ d0 d1 _ _) => [d0; d1]
    | AsyncNvvm (NvvmSmemLoadAt _ dst _ _) => [dst]
    | AsyncSeq x y => pck_regs x ++ pck_regs y
    | AsyncLocalIf _ x => pck_regs x
    | AsyncBranchIf _ x eo => pck_regs x ++ match eo with Some y => pck_regs y | None => [] end
    | AsyncBranchIfV _ r x y => pck_regs x ++ pck_regs y ++ map br_then r ++ map br_else r ++ map br_out r
    | AsyncFor _ _ _ _ _ b => pck_regs b
    | _ => []
    end.

  Definition pck_no_ar (l : list nat) : bool := forallb (fun r => negb (nat_in_list r AR)) l.

  (** Pure scalar/global/accumulator-zero/read statements (no SMEM/barrier/wgmma-issue). *)
  Fixpoint pck_sc_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSkip | AsyncPrim _ => true
    | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
    | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
    | AsyncNvvm (NvvmTmapPtr _ _)
    | AsyncNvvm (NvvmSmemDescSw128 _ _ _ _)
    | AsyncNvvm (NvvmWgmmaAccZero _ _ _)
    | AsyncNvvm (NvvmWgmmaAccRead _ _ _ _ _)
    | AsyncNvvm (NvvmShflSyncBfly _ _ _ _ _)
    | AsyncNvvm (NvvmShflSyncIdx _ _ _ _ _)
    | AsyncNvvm (NvvmHwEx2Approx _ _)
    | AsyncNvvm (NvvmHwRcpApprox _ _)
    | AsyncNvvm (NvvmHwTanhApprox _ _)
    | AsyncNvvm (NvvmHwRsqrtApprox _ _) => true
    | AsyncSeq x y => pck_sc_okb x && pck_sc_okb y
    | AsyncLocalIf _ x => pck_sc_okb x
    | AsyncBranchIf _ x eo => pck_sc_okb x && match eo with Some y => pck_sc_okb y | None => true end
    | AsyncBranchIfV _ _ x y => pck_sc_okb x && pck_sc_okb y
    | AsyncFor _ _ _ _ ia b =>
        forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) ia && pck_sc_okb b
    | _ => false
    end.

  (** Scalar statements that do NOT touch any accumulator group in [AR]. *)
  Fixpoint pck_scx_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSkip => true
    | AsyncPrim pr => pck_no_ar (map fst (primitive_operands pr) ++ map fst (primitive_results pr))
    | AsyncNvvm (NvvmGlobalPtr dst mref _ _ off) => pck_no_ar [mref; off; dst]
    | AsyncNvvm (NvvmGlobalVecStore _ vals mref _ _ ix _) => pck_no_ar (vals ++ [mref; ix])
    | AsyncNvvm (NvvmTmapPtr dst mref) => pck_no_ar [mref; dst]
    | AsyncNvvm (NvvmSmemDescSw128 dst _ off _) => pck_no_ar [off; dst]
    | AsyncNvvm (NvvmShflSyncBfly dst mask val off cl)
    | AsyncNvvm (NvvmShflSyncIdx dst mask val off cl) => pck_no_ar [mask; val; off; cl; dst]
    | AsyncNvvm (NvvmHwEx2Approx dst src) | AsyncNvvm (NvvmHwRcpApprox dst src)
    | AsyncNvvm (NvvmHwTanhApprox dst src) | AsyncNvvm (NvvmHwRsqrtApprox dst src) => pck_no_ar [src; dst]
    | AsyncSeq x y => pck_scx_okb x && pck_scx_okb y
    | AsyncLocalIf _ x => pck_scx_okb x
    | AsyncBranchIf _ x eo => pck_scx_okb x && match eo with Some y => pck_scx_okb y | None => true end
    | AsyncBranchIfV _ r x y =>
        pck_scx_okb x && pck_scx_okb y && pck_no_ar (map br_then r ++ map br_else r ++ map br_out r)
    | AsyncFor _ _ _ _ ia b =>
        forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) ia && pck_scx_okb b
    | _ => false
    end.

  Definition pck_slot_okb (r : smem_slot_ref) : bool :=
    Nat.eqb (ssr_stage r) 0 && nat_in_list (ssr_buf r) ob.

  (** Consumer read phase: in [read_mode], generic loads from [ob] at stage 0 + [pck_scx_okb];
      otherwise pure [pck_scx_okb]. *)
  Fixpoint pck_rd_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSeq x y => pck_rd_okb x && pck_rd_okb y
    | AsyncBranchIfV _ rs tb eb =>
        pck_rd_okb tb && pck_rd_okb eb &&
        pck_no_ar (map br_then rs ++ map br_else rs ++ map br_out rs)
    | AsyncNvvm (NvvmSmemLoadAt _ dst r _) =>
        read_mode && pck_slot_okb r && pck_no_ar [dst]
    | AsyncNvvm (NvvmSmemLoadVec2At _ d0 d1 r _) =>
        read_mode && pck_slot_okb r && pck_no_ar [d0; d1]
    | AsyncNvvm (NvvmSmemLoadVec4At _ d0 d1 d2 d3 r _) =>
        read_mode && pck_slot_okb r && pck_no_ar [d0; d1; d2; d3]
    | _ => pck_scx_okb s
    end.

  (** Consumer issue phase: [wgmma]s on [ob] at stage 0 into [AR], plus [pck_scx_okb] (e.g. SW128 desc). *)
  Fixpoint pck_iss_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSeq x y => pck_iss_okb x && pck_iss_okb y
    | AsyncNvvm (NvvmWgmmaMmaAsync acc da db _ _ _ _ _ _) =>
        pck_slot_okb da && pck_slot_okb db && negb (Nat.eqb (ssr_buf da) (ssr_buf db)) &&
        nat_in_list (arr_reg_group acc) AR
    | AsyncNvvm (NvvmWgmmaMmaAsyncFp8 acc da db _ _ _ _ _ _)
    | AsyncNvvm (NvvmWgmmaMmaAsyncFp16 acc da db _ _ _ _ _ _)
    | AsyncNvvm (NvvmWgmmaMmaAsyncFp8Fmt _ _ acc da db _ _ _ _ _ _) =>
        pck_slot_okb da && pck_slot_okb db && negb (Nat.eqb (ssr_buf da) (ssr_buf db)) &&
        nat_in_list (arr_reg_group acc) AR
    | AsyncNvvm (NvvmWgmmaMmaAsyncDesc acc da db sa sb _ _ _ _ _ _) =>
        pck_slot_okb sa && pck_slot_okb sb && negb (Nat.eqb (ssr_buf sa) (ssr_buf sb)) &&
        nat_in_list (arr_reg_group acc) AR && pck_no_ar [da; db]
    | AsyncNvvm (NvvmWgmmaMmaAsyncRs _ acc a0 a1 a2 a3 db one sb _ _ _) =>
        pck_slot_okb sb && nat_in_list (arr_reg_group acc) AR &&
        pck_no_ar [a0; a1; a2; a3; db; one]
    | _ => pck_scx_okb s
    end.

  (** Producer TMA list: matches [ob] in exact order, stage 0, mbarrier 0, no multicast. *)
  Definition pck_tma_op_okb (b : nat) (op : nvvm_op) : bool :=
    match op with
    | NvvmCpAsyncBulkTensorLoad r _ m _ None _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | NvvmCpAsyncBulkTensorLoadN _ r _ m _ _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | NvvmTmaIm2colLoad r _ m _ _ _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | _ => false
    end.

  Definition pck_tmas_okb (ops : list nvvm_op) : bool :=
    Nat.eqb (length ops) (length ob) &&
    forallb (fun bo => pck_tma_op_okb (fst bo) (snd bo)) (combine ob ops).

  Definition pck_okb (k : pckernel) : bool :=
    pck_lay_okb &&
    pck_sc_okb (pck_init k) &&
    pck_sc_okb (pck_prod_pre k) &&
    pck_sc_okb (pck_prod_tile_pre k) &&
    pck_sc_okb (pck_prod_chunk_pre k) &&
    pck_sc_okb (pck_prod_chunk_mid k) &&
    pck_tmas_okb (pck_prod_tmas k) &&
    pck_sc_okb (pck_prod_chunk_post k) &&
    pck_sc_okb (pck_cons_pre k) &&
    pck_sc_okb (pck_cons_tile_pre k) &&
    pck_scx_okb (pck_cons_chunk_pre k) &&
    pck_rd_okb (pck_cons_chunk_rd k) &&
    pck_iss_okb (pck_cons_chunk_iss k) &&
    pck_scx_okb (pck_cons_chunk_mid k) &&
    pck_sc_okb (pck_cons_tile_epi k) &&
    pck_sc_okb (pck_tail_pre k) &&
    pck_sc_okb (pck_tail_post k).

  (** ** Per-role trace projection *)
  Section Trace.
    Variable bo : list nat -> bool.
    Variable tc : list nat -> nat.
    Variables T C : nat.

    Definition pck_str (r : role_id) (el : bool) (it : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
      stmt_trace pck_threads bo tc pck_cfg [r] el it p s.

    Definition pck_prod_tile_trace (t : nat) (k : pckernel) : list epoch_action :=
      pck_str n_cons true (t * C) [1; 0; t] (pck_prod_tile_pre k) ++
      flat_map (fun pk =>
        let g := t * C + pk in
        pck_str n_cons true g [1; 1; t; pk] (pck_prod_chunk_pre k) ++
        pck_str n_cons true g [1; 2; t; pk]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (pck_prod_par k) (pck_ticks k))) ++
        pck_str n_cons true g [1; 3; t; pk] (pck_prod_chunk_mid k) ++
        pck_str n_cons true g [1; 4; t; pk]
          (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (pck_tx_ssa k) (pck_tx_bytes k)))
                    (async_seq (map AsyncNvvm (pck_prod_tmas k)))) ++
        pck_str n_cons true g [1; 5; t; pk] (pck_prod_chunk_post k))
        (seq 0 C).

    Definition pck_cons_tile_trace (c t : nat) (k : pckernel) : list epoch_action :=
      pck_str c false (t * C) [2; 0; t] (pck_cons_tile_pre k) ++
      flat_map (fun ck =>
        let g := t * C + ck in
        pck_str c false g [2; 1; t; ck] (pck_cons_chunk_pre k) ++
        pck_str c false g [2; 2; t; ck]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (pck_cons_par k) (pck_ticks k))) ++
        pck_str c false g [2; 3; t; ck] (pck_cons_chunk_rd k) ++
        [ActWgmmaFence c] ++
        pck_str c false g [2; 4; t; ck] (pck_cons_chunk_iss k) ++
        [ActWgmmaCommit c] ++
        (if read_mode then [ActFenceProxyAsync c false] else []) ++
        pck_str c false g [2; 5; t; ck] (pck_cons_chunk_mid k) ++
        (if negb (ck =? 0) then
           [ActWgmmaWait c 1] ++
           pck_str c false g [2; 6; t; ck]
             (AsyncNvvm (NvvmMbarArriveStage (pck_prev_tok k) (mk_mbar_ref R) (R - 1) None))
         else []))
        (seq 0 C) ++
      [ActWgmmaWait c 0] ++
      pck_str c false (t * C + C) [2; 7; t]
        (AsyncNvvm (NvvmMbarArriveStage (pck_last_tok k) (mk_mbar_ref R) (R - 1) None)) ++
      pck_str c false (t * C + C) [2; 8; t] (pck_cons_tile_epi k).

    Definition pck_trace (k : pckernel) : role_progs :=
      fun r =>
        if r <? S n_cons then
          pck_str r false 0 [0; 0] (pck_init k) ++
          (if r =? n_cons then mbar_init_acts pck_rp else []) ++
          [pc_bar0 pck_rp] ++
          (if r <? n_cons then
             pck_str r false 0 [2] (pck_cons_pre k) ++
             flat_map (fun t => pck_cons_tile_trace r t k) (seq 0 T)
           else
             pck_str n_cons false 0 [1] (pck_prod_pre k) ++
             flat_map (fun t => pck_prod_tile_trace t k) (seq 0 T)) ++
          pck_str r false 0 [3; 0] (pck_tail_pre k) ++
          (if trailing_bar then [pc_bar0 pck_rp] else []) ++
          pck_str r false 0 [3; 1] (pck_tail_post k)
        else [].
  End Trace.

  (** ** Soundness proof: [pck_okb] -> [bridge_safe /\ thread_phased] via [PhasedKnow.pc_program_sound] *)
  Section Sound.
    Hypothesis Hlay : pck_lay_okb = true.

    Lemma pck_lay_parts :
      1 <= n_cons /\ 0 < prod_threads /\ prod_threads mod 32 = 0 /\ 2 <= R /\
      ob <> [] /\ NoDup ob /\
      rs_roles rs = seq 0 (S n_cons) /\ rs_num_stages rs = R /\ rs_mbar_depth rs = R /\
      rs_parity_phased rs = true /\ rs_parity_flip rs 0 = false /\ rs_parity_flip rs R = true /\
      (forall s, s < R -> rs_tokens rs s = length ob) /\
      (forall b, In b ob -> rs_slot_depth rs b = R) /\
      (forall a b, In a ob -> In b ob -> a = b \/ base a + R <= base b \/ base b + R <= base a).
    Proof.
      unfold pck_lay_okb in Hlay. repeat rewrite andb_true_iff in Hlay.
      destruct Hlay as ((((((((((((((H1 & H2) & H3) & H4) & H5) & H6) & H7) & H8) & H9) & H10) & H11) & H12) & H13) & H14) & H15).
      apply Nat.leb_le in H1, H4. apply Nat.ltb_lt in H2. apply Nat.eqb_eq in H3, H8, H9.
      apply negb_true_iff in H11.
      assert (Hob_ne : ob <> []) by (destruct ob; [discriminate | discriminate]).
      assert (Hob_nd : NoDup ob).
      { clear - H6. induction ob as [|x l IH]; [constructor|].
        cbn [nodupb] in H6. apply andb_prop in H6 as [Hnin H6].
        constructor; [|exact (IH H6)]. intros Hin.
        apply nat_in_list_true_iff in Hin. rewrite Hin in Hnin. discriminate. }
      assert (Hroles : rs_roles rs = seq 0 (S n_cons)) by (apply nat_list_eqb_eq; exact H7).
      repeat split; try assumption.
      - intros s Hs. apply Nat.eqb_eq. rewrite forallb_forall in H13.
        apply H13, in_seq. lia.
      - intros b Hb. apply Nat.eqb_eq. rewrite forallb_forall in H14. exact (H14 b Hb).
      - intros a b Ha Hb. rewrite forallb_forall in H15. pose proof (H15 a Ha) as H15a.
        rewrite forallb_forall in H15a. pose proof (H15a b Hb) as H15ab.
        rewrite !orb_true_iff in H15ab. destruct H15ab as [[Heq|Hle1]|Hle2].
        + left. apply Nat.eqb_eq. exact Heq.
        + right; left. apply Nat.leb_le. exact Hle1.
        + right; right. apply Nat.leb_le. exact Hle2.
    Qed.

    Lemma pck_list_max_ge : forall xs x, In x xs -> x <= list_max xs.
    Proof.
      induction xs as [|a xs IH]; intros x Hin; [contradiction|].
      unfold list_max; cbn [fold_right]. fold (list_max xs).
      destruct Hin as [<-|Hin]; [lia|specialize (IH x Hin); lia].
    Qed.

    Lemma pck_rp_wf : pc_ring_wf pck_rp.
    Proof.
      destruct pck_lay_parts as (Hnc & Hpt & Hpt32 & HR & Hne & Hnd & _ & _ & _ & _ & _ & _ & _ & _ & Hdisj).
      constructor; cbn [pcr_n_cons pcr_prod_threads pcr_R pcr_init_role pcr_stage_slots pcr_n_slots pcr_vote_slot pcr_bulk_slots pcr_conv_mode pck_rp];
        try assumption; try lia.
      - intros s Hs. split; [|split].
        + intros Hmap. destruct ob; [contradiction | discriminate Hmap].
        + clear - Hnd Hdisj HR Hs. induction ob as [|a l IH]; [constructor|].
          inversion Hnd as [|? ? Hnin Hnd']; subst. cbn [map]. constructor.
          * intros Hin. apply in_map_iff in Hin as [b [Heq Hb]].
            destruct (Hdisj a b (or_introl eq_refl) (or_intror Hb)) as [Hab | [H1 | H2]]; [subst b; contradiction | lia | lia].
          * apply IH; [exact Hnd' | intros x y Hx Hy; apply Hdisj; right; assumption].
        + apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [b [<- Hb]].
          assert (Hle : base b + R - 1 <= list_max (map (fun b0 => base b0 + R - 1) ob)).
          { apply pck_list_max_ge, in_map_iff. exists b. split; auto. }
          lia.
      - intros s1 s2 x Hs1 Hs2 Hne' Hx1 Hx2.
        apply in_map_iff in Hx1 as [a [Ha1 Ha]].
        apply in_map_iff in Hx2 as [b [Hb2 Hb]].
        destruct (Hdisj a b Ha Hb) as [<- | [H1 | H2]]; lia.
      - intros [c [_ [H|H]]]; contradiction.
      - intros c vs _ H; discriminate H.
      - intros c _; split; [constructor | split; [constructor | intros x []]].
    Qed.

    Lemma pck_slot_index_ob : forall b it,
      In b ob -> acc_slot_index pck_cfg (mk_smem_slot_ref b 0) it = base b + it mod R.
    Proof.
      intros b it Hb. destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _).
      cbn [acc_slot_index pck_cfg ring_spec_cfg]. unfold rs_slot_index, mk_smem_slot_ref. cbn [ssr_buf ssr_stage].
      rewrite Nat.add_0_r, (Hdep b Hb). reflexivity.
    Qed.

    Lemma pck_mbar_index_full : forall it,
      acc_mbar_index pck_cfg (mk_mbar_ref 0) it = m_full (it mod R).
    Proof.
      intros it. destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _).
      cbn [acc_mbar_index pck_cfg ring_spec_cfg]. unfold rs_mbar_index, mk_mbar_ref, m_full. cbn [mr_id].
      rewrite Hmd. lia.
    Qed.

    Lemma pck_mbar_index_empty : forall it,
      acc_mbar_index pck_cfg (mk_mbar_ref R) it = m_empty pck_rp (it mod R).
    Proof.
      intros it. destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _).
      cbn [acc_mbar_index pck_cfg ring_spec_cfg]. unfold rs_mbar_index, mk_mbar_ref, m_empty. cbn [mr_id pcr_R pck_rp].
      rewrite Hmd. reflexivity.
    Qed.

    Lemma pck_parity_full : forall it,
      acc_mbar_parity pck_cfg (mk_mbar_ref 0) it = Nat.odd (it / R).
    Proof.
      intros it. destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & Hph & Hf0 & _).
      cbn [acc_mbar_parity pck_cfg ring_spec_cfg]. unfold rs_parity, mk_mbar_ref. cbn [mr_id].
      rewrite Hph, Hmd, Hf0. destruct (Nat.odd (it / R)); reflexivity.
    Qed.

    Lemma pck_parity_empty : forall it,
      acc_mbar_parity pck_cfg (mk_mbar_ref R) it = negb (Nat.odd (it / R)).
    Proof.
      intros it. destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & Hph & _ & HfR & _).
      cbn [acc_mbar_parity pck_cfg ring_spec_cfg]. unfold rs_parity, mk_mbar_ref. cbn [mr_id].
      rewrite Hph, Hmd, HfR. destruct (Nat.odd (it / R)); reflexivity.
    Qed.

    Lemma pck_tokens_full : forall it,
      acc_mbar_tokens pck_cfg (m_full (it mod R)) = length (pcr_stage_slots pck_rp (it mod R)).
    Proof.
      intros it. destruct pck_lay_parts as (_ & _ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & Htok & _).
      cbn [acc_mbar_tokens pck_cfg ring_spec_cfg pcr_stage_slots pck_rp].
      rewrite length_map. unfold m_full. apply Htok. apply Nat.mod_upper_bound; lia.
    Qed.

    Lemma pck_stage_prev_mod : forall g, 1 <= g -> (g + (R - 1)) mod R = (g - 1) mod R.
    Proof.
      intros g Hg. destruct pck_lay_parts as (_ & _ & _ & HR & _).
      replace (g + (R - 1)) with ((g - 1) + 1 * R) by lia.
      rewrite Nat.Div0.mod_add by lia. reflexivity.
    Qed.

    (** *** Statement checker soundness lemmas *)

    Lemma forallb_app_iff : forall A (f : A -> bool) l1 l2,
      forallb f (l1 ++ l2) = true <-> forallb f l1 = true /\ forallb f l2 = true.
    Proof. intros; rewrite forallb_app, andb_true_iff; tauto. Qed.

    Lemma forallb_concat : forall A (f : A -> bool) ls,
      (forall l, In l ls -> forallb f l = true) -> forallb f (concat ls) = true.
    Proof.
      induction ls as [|l ls IH]; intros H; [reflexivity|].
      cbn [concat]. rewrite forallb_app, (H l (or_introl eq_refl)), IH; [reflexivity|].
      intros l' Hl'; apply H; right; exact Hl'.
    Qed.

    Lemma forallb_flat_map : forall A B (f : B -> bool) (g : A -> list B) xs,
      (forall x, In x xs -> forallb f (g x) = true) -> forallb f (flat_map g xs) = true.
    Proof.
      induction xs as [|x xs IH]; intros H; [reflexivity|].
      cbn [flat_map]. rewrite forallb_app, (H x (or_introl eq_refl)), IH; [reflexivity|].
      intros y Hy; apply H; right; exact Hy.
    Qed.

    Lemma forallb_map_sc : forall A r (f : A -> epoch_action) (xs : list A),
      (forall x, is_sc_r r (f x) = true) -> forallb (is_sc_r r) (map f xs) = true.
    Proof.
      intros A r f xs Hf. induction xs as [|x xs IH]; [reflexivity|].
      cbn [map forallb]. rewrite Hf, IH. reflexivity.
    Qed.

    Lemma forallb_map_scx : forall A r (f : A -> epoch_action) (xs : list A),
      (forall x, In x xs -> is_scx_r AR r (f x) = true) -> forallb (is_scx_r AR r) (map f xs) = true.
    Proof.
      intros A r f xs. induction xs as [|x xs IH]; intros Hf; [reflexivity|].
      cbn [map forallb]. rewrite (Hf x (or_introl eq_refl)), IH; [reflexivity|].
      intros y Hy; apply Hf; right; exact Hy.
    Qed.

    Lemma pck_sc_trace_ok : forall bo tc r el it p s,
      pck_sc_okb s = true ->
      forallb (is_sc_r r) (pck_str bo tc r el it p s) = true.
    Proof.
      intros bo tc r el it p s. revert it p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH
                     | pred active el' tb eo IHt IHe
                     | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros it p Hok; cbn [pck_sc_okb] in Hok; try discriminate.
      - unfold pck_str. cbn [stmt_trace lower_prim_actions flat_map app].
        rewrite app_nil_r, forallb_app, andb_true_iff. split;
          apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl.
      - destruct op; try discriminate; unfold pck_str; cbn [stmt_trace lower_nvvm_op flat_map map app];
          rewrite ?app_nil_r, ?forallb_app, ?andb_true_iff;
          try (cbn [forallb is_sc_r]; rewrite ?Nat.eqb_refl; reflexivity);
          try (apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl);
          try (cbn [forallb is_sc_r]; rewrite Nat.eqb_refl; cbn [andb];
               apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl).
      - apply andb_prop in Hok as [_ Hok]. unfold pck_str. cbn [stmt_trace].
        apply forallb_concat. intros l Hl. apply in_map_iff in Hl as [k [<- _]].
        apply IH. exact Hok.
      - apply andb_prop in Hok as [Ht He]. unfold pck_str. cbn [stmt_trace].
        destruct (bo p); [apply IHt; exact Ht|].
        destruct eo as [eb|]; [apply IHe; exact He | reflexivity].
      - apply andb_prop in Hok as [H1 H2]. unfold pck_str. cbn [stmt_trace].
        rewrite forallb_app. change (stmt_trace pck_threads bo tc pck_cfg [r] el) with (pck_str bo tc r el).
        rewrite (IH1 _ _ H1), (IH2 _ _ H2). reflexivity.
      - reflexivity.
      - unfold pck_str. cbn [stmt_trace]. apply IHl; exact Hok.
      - apply andb_prop in Hok as [Ht He]. unfold pck_str. cbn [stmt_trace].
        change (stmt_trace pck_threads bo tc pck_cfg [r] el) with (pck_str bo tc r el).
        destruct (bo p); rewrite forallb_app;
          [rewrite (IHvt _ _ Ht) | rewrite (IHve _ _ He)]; cbn [andb];
          unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app];
          rewrite app_nil_r, forallb_app, andb_true_iff; split;
          apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl.
    Qed.

    Lemma pck_no_ar_in : forall l x, pck_no_ar l = true -> In x l -> negb (nat_in_list x AR) = true.
    Proof. intros l x H Hin. unfold pck_no_ar in H. rewrite forallb_forall in H. exact (H x Hin). Qed.

    Lemma pck_scx_trace_ok : forall bo tc r el it p s,
      pck_scx_okb s = true ->
      forallb (is_scx_r AR r) (pck_str bo tc r el it p s) = true.
    Proof.
      intros bo tc r el it p s. revert it p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH
                     | pred active el' tb eo IHt IHe
                     | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros it p Hok; cbn [pck_scx_okb] in Hok; try discriminate.
      - unfold pck_str. cbn [stmt_trace lower_prim_actions flat_map app].
        rewrite app_nil_r, forallb_app, andb_true_iff. split; apply forallb_map_scx; intros x Hx;
          cbn [is_scx_r]; rewrite Nat.eqb_refl; cbn [andb];
          apply (pck_no_ar_in _ _ Hok); apply in_or_app; [left | right]; apply in_map; exact Hx.
      - destruct op; try discriminate; unfold pck_str; cbn [stmt_trace lower_nvvm_op flat_map map app];
          rewrite ?app_nil_r.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + apply forallb_map_scx; intros x Hx. cbn [is_scx_r]. rewrite Nat.eqb_refl. cbn [andb].
          exact (pck_no_ar_in _ _ Hok Hx).
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
        + cbn [forallb is_scx_r]. rewrite !Nat.eqb_refl. cbn [andb].
          unfold pck_no_ar in Hok. cbn [forallb] in Hok. rewrite !andb_true_r in Hok |- *. exact Hok.
      - apply andb_prop in Hok as [_ Hok]. unfold pck_str. cbn [stmt_trace].
        apply forallb_concat. intros l Hl. apply in_map_iff in Hl as [k [<- _]].
        apply IH. exact Hok.
      - apply andb_prop in Hok as [Ht He]. unfold pck_str. cbn [stmt_trace].
        destruct (bo p); [apply IHt; exact Ht|].
        destruct eo as [eb|]; [apply IHe; exact He | reflexivity].
      - apply andb_prop in Hok as [H1 H2]. unfold pck_str. cbn [stmt_trace].
        rewrite forallb_app. change (stmt_trace pck_threads bo tc pck_cfg [r] el) with (pck_str bo tc r el).
        rewrite (IH1 _ _ H1), (IH2 _ _ H2). reflexivity.
      - reflexivity.
      - unfold pck_str. cbn [stmt_trace]. apply IHl; exact Hok.
      - apply andb_prop in Hok as [Hte Hbr]. apply andb_prop in Hte as [Ht He].
        unfold pck_str. cbn [stmt_trace].
        change (stmt_trace pck_threads bo tc pck_cfg [r] el) with (pck_str bo tc r el).
        destruct (bo p); rewrite forallb_app.
        + rewrite (IHvt _ _ Ht). cbn [andb]. unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app].
          rewrite app_nil_r, forallb_app, andb_true_iff; split; apply forallb_map_scx; intros x Hx;
            cbn [is_scx_r]; rewrite Nat.eqb_refl; cbn [andb];
            apply in_map_iff in Hx as [br [<- Hbrin]]; cbn [fst];
            apply (pck_no_ar_in _ _ Hbr);
            [apply in_or_app; left; apply in_map; exact Hbrin
            |apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin].
        + rewrite (IHve _ _ He). cbn [andb]. unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app].
          rewrite app_nil_r, forallb_app, andb_true_iff; split; apply forallb_map_scx; intros x Hx;
            cbn [is_scx_r]; rewrite Nat.eqb_refl; cbn [andb];
            apply in_map_iff in Hx as [br [<- Hbrin]]; cbn [fst];
            apply (pck_no_ar_in _ _ Hbr);
            [apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hbrin
            |apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin].
    Qed.

    Lemma pck_slot_in_stage : forall r it,
      pck_slot_okb r = true ->
      nat_in_list (acc_slot_index pck_cfg r it) (pcr_stage_slots pck_rp (it mod R)) = true.
    Proof.
      intros r it H. unfold pck_slot_okb in H. apply andb_prop in H as [Hst Hbuf].
      apply Nat.eqb_eq in Hst. apply nat_in_list_true_iff in Hbuf.
      destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _).
      cbn [acc_slot_index pck_cfg ring_spec_cfg pcr_stage_slots pck_rp]. unfold rs_slot_index.
      rewrite Hst, Nat.add_0_r, (Hdep _ Hbuf).
      apply nat_in_list_true_iff, in_map_iff. exists (ssr_buf r). split; auto.
    Qed.

    Lemma pck_rd_trace_ok : forall bo tc c el it p s,
      pck_rd_okb s = true ->
      forallb (if read_mode then is_rd_r pck_rp c (it mod R) else is_scx_r AR c)
        (pck_str bo tc c el it p s) = true.
    Proof.
      intros bo tc c el it p s. revert p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH
                     | pred active el' tb eo IHt IHe
                     | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros p Hok.
      all: try (
        match goal with
        | |- context [pck_str _ _ _ _ _ _ ?s0] =>
            pose proof (pck_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
            destruct read_mode; [|exact Htr];
            apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
            unfold is_rd_r; cbn [pcr_AR pck_rp]; rewrite (Htr a Ha); reflexivity
        end).
      - (* AsyncNvvm *)
        destruct op;
        try (cbn [pck_rd_okb pck_scx_okb] in Hok; discriminate);
        try (
          match goal with
          | |- context [pck_str _ _ _ _ _ _ ?s0] =>
              pose proof (pck_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
              destruct read_mode; [|exact Htr];
              apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
              unfold is_rd_r; cbn [pcr_AR pck_rp]; rewrite (Htr a Ha); reflexivity
          end).
        + (* NvvmSmemLoadAt *)
          cbn [pck_rd_okb] in Hok. apply andb_prop in Hok as [Hrm Hno]. apply andb_prop in Hrm as [Hrm Hsl].
          rewrite Hrm. unfold pck_str. cbn [stmt_trace lower_nvvm_op flat_map app forallb].
          unfold is_rd_r. cbn [is_scx_r orb pcr_AR pck_rp]. rewrite !Nat.eqb_refl. cbn [andb].
          rewrite (pck_slot_in_stage _ it Hsl).
          unfold pck_no_ar in Hno. cbn [forallb] in Hno. rewrite andb_true_r in Hno. rewrite Hno. reflexivity.
        + (* NvvmSmemLoadVec2At *)
          cbn [pck_rd_okb] in Hok. apply andb_prop in Hok as [Hrm Hno]. apply andb_prop in Hrm as [Hrm Hsl].
          rewrite Hrm. unfold pck_str. cbn [stmt_trace lower_nvvm_op flat_map app forallb].
          unfold is_rd_r. cbn [is_scx_r orb pcr_AR pck_rp]. rewrite !Nat.eqb_refl. cbn [andb].
          rewrite (pck_slot_in_stage _ it Hsl).
          unfold pck_no_ar in Hno. cbn [forallb] in Hno. apply andb_prop in Hno as [Hd0 Hd1].
          rewrite andb_true_r in Hd1. rewrite Hd0, Hd1. reflexivity.
        + (* NvvmSmemLoadVec4At *)
          cbn [pck_rd_okb] in Hok. apply andb_prop in Hok as [Hrm Hno]. apply andb_prop in Hrm as [Hrm Hsl].
          rewrite Hrm. unfold pck_str. cbn [stmt_trace lower_nvvm_op flat_map app forallb].
          unfold is_rd_r. cbn [is_scx_r orb pcr_AR pck_rp]. rewrite !Nat.eqb_refl. cbn [andb].
          rewrite (pck_slot_in_stage _ it Hsl).
          unfold pck_no_ar in Hno. cbn [forallb] in Hno. repeat rewrite andb_true_iff in Hno.
          destruct Hno as (Hd0 & Hd1 & Hd2 & Hd3 & _). rewrite Hd0, Hd1, Hd2, Hd3. reflexivity.
      - (* AsyncSeq *)
        cbn [pck_rd_okb] in Hok. apply andb_prop in Hok as [H1 H2].
        unfold pck_str. cbn [stmt_trace]. rewrite forallb_app.
        change (stmt_trace pck_threads bo tc pck_cfg [c] el) with (pck_str bo tc c el).
        rewrite (IH1 _ H1), (IH2 _ H2). reflexivity.
      - (* AsyncBranchIfV *)
        cbn [pck_rd_okb] in Hok. apply andb_prop in Hok as [Hte Hbr]. apply andb_prop in Hte as [H1 H2].
        unfold pck_str. cbn [stmt_trace].
        change (stmt_trace pck_threads bo tc pck_cfg [c] el) with (pck_str bo tc c el).
        assert (Hcarry : forall f, (forall br, In br vrs -> negb (nat_in_list (f br) AR) = true) ->
          forallb (if read_mode then is_rd_r pck_rp c (it mod R) else is_scx_r AR c)
            (lower_prim_actions [c] (brv_carry_prim f vrs)) = true).
        { intros f Hf. unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app].
          rewrite app_nil_r, forallb_app, andb_true_iff; split; apply forallb_forall; intros a Ha;
            apply in_map_iff in Ha as [x [<- Hx]]; apply in_map_iff in Hx as [br [<- Hbrin]];
            destruct read_mode; unfold is_rd_r, is_scx_r; cbn [orb andb pcr_AR pck_rp fst];
            rewrite Nat.eqb_refl; cbn [andb];
            [rewrite (Hf _ Hbrin) | rewrite (Hf _ Hbrin)
            |rewrite (pck_no_ar_in _ _ Hbr); [|apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin]
            |rewrite (pck_no_ar_in _ _ Hbr); [|apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin]];
            reflexivity. }
        destruct (bo p); rewrite forallb_app; [rewrite (IHvt _ H1) | rewrite (IHve _ H2)]; cbn [andb]; apply Hcarry;
          intros br Hbrin; apply (pck_no_ar_in _ _ Hbr);
          [apply in_or_app; left; apply in_map; exact Hbrin
          |apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hbrin].
    Qed.

    Lemma pck_slot_neq_ob : forall s1 s2 it,
      pck_slot_okb s1 = true -> pck_slot_okb s2 = true ->
      ssr_buf s1 <> ssr_buf s2 ->
      acc_slot_index pck_cfg s1 it <> acc_slot_index pck_cfg s2 it.
    Proof.
      intros s1 s2 it H1 H2 Hne.
      unfold pck_slot_okb in H1, H2.
      apply andb_prop in H1 as [Hst1 Hb1]. apply andb_prop in H2 as [Hst2 Hb2].
      apply Nat.eqb_eq in Hst1, Hst2. apply nat_in_list_true_iff in Hb1, Hb2.
      destruct pck_lay_parts as (_ & _ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & Hdisj).
      cbn [acc_slot_index pck_cfg ring_spec_cfg]. unfold rs_slot_index.
      rewrite Hst1, Hst2, !Nat.add_0_r, (Hdep _ Hb1), (Hdep _ Hb2).
      destruct (Hdisj _ _ Hb1 Hb2) as [Heq | [Hle | Hle]]; [contradiction | lia | lia].
    Qed.

    Lemma pck_iss_trace_ok : forall bo tc c el it p s,
      pck_iss_okb s = true ->
      forallb (is_iss_r pck_rp c (it mod R)) (pck_str bo tc c el it p s) = true.
    Proof.
      intros bo tc c el it p s. revert p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH
                     | pred active el' tb eo IHt IHe
                     | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros p Hok.
      all: try (
        match goal with
        | |- context [pck_str _ _ _ _ _ _ ?s0] =>
            pose proof (pck_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
            apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
            unfold is_iss_r; cbn [pcr_AR pck_rp]; rewrite (Htr a Ha); reflexivity
        end).
      - (* AsyncNvvm *)
        destruct op;
        try (cbn [pck_iss_okb pck_scx_okb] in Hok; discriminate);
        try (
          match goal with
          | |- context [pck_str _ _ _ _ _ _ ?s0] =>
              pose proof (pck_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
              apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
              unfold is_iss_r; cbn [pcr_AR pck_rp]; rewrite (Htr a Ha); reflexivity
          end).
        + (* NvvmWgmmaMmaAsync *)
          cbn [pck_iss_okb] in Hok. repeat rewrite andb_true_iff in Hok.
          destruct Hok as (((Hs1 & Hs2) & Hne) & Har).
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold pck_str. cbn [stmt_trace lower_nvvm_op map forallb].
          unfold is_iss_r. cbn [is_scx_r orb forallb pcr_AR pck_rp].
          assert (Hnd2 : nodupb [acc_slot_index pck_cfg desc_a it; acc_slot_index pck_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pck_slot_neq_ob; [exact Hs1 | exact Hs2 | exact Hne | symmetry; exact E] | constructor; [intros [] | constructor]]).
          rewrite Nat.eqb_refl, Hnd2, (pck_slot_in_stage _ it Hs1), (pck_slot_in_stage _ it Hs2), Har.
          reflexivity.
        + (* NvvmWgmmaMmaAsyncFp8 *)
          cbn [pck_iss_okb] in Hok. repeat rewrite andb_true_iff in Hok.
          destruct Hok as (((Hs1 & Hs2) & Hne) & Har).
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold pck_str. cbn [stmt_trace lower_nvvm_op map forallb].
          unfold is_iss_r. cbn [is_scx_r orb forallb pcr_AR pck_rp].
          assert (Hnd2 : nodupb [acc_slot_index pck_cfg desc_a it; acc_slot_index pck_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pck_slot_neq_ob; [exact Hs1 | exact Hs2 | exact Hne | symmetry; exact E] | constructor; [intros [] | constructor]]).
          rewrite Nat.eqb_refl, Hnd2, (pck_slot_in_stage _ it Hs1), (pck_slot_in_stage _ it Hs2), Har.
          reflexivity.
        + (* NvvmWgmmaMmaAsyncDesc *)
          cbn [pck_iss_okb] in Hok. repeat rewrite andb_true_iff in Hok.
          destruct Hok as ((((Hs1 & Hs2) & Hne) & Har) & Hno).
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold pck_no_ar in Hno. cbn [forallb] in Hno. apply andb_prop in Hno as [Hda Hdb].
          rewrite andb_true_r in Hdb.
          unfold pck_str. cbn [stmt_trace lower_nvvm_op flat_map app forallb].
          unfold is_iss_r. cbn [is_scx_r orb forallb pcr_AR pck_rp].
          assert (Hnd2 : nodupb [acc_slot_index pck_cfg sa it; acc_slot_index pck_cfg sb it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pck_slot_neq_ob; [exact Hs1 | exact Hs2 | exact Hne | symmetry; exact E] | constructor; [intros [] | constructor]]).
          rewrite !Nat.eqb_refl, Hda, Hdb, Hnd2, (pck_slot_in_stage _ it Hs1), (pck_slot_in_stage _ it Hs2), Har.
          reflexivity.
        + (* NvvmWgmmaMmaAsyncRs *)
          cbn [pck_iss_okb] in Hok. repeat rewrite andb_true_iff in Hok.
          destruct Hok as ((Hsb & Har) & Hno).
          unfold pck_no_ar in Hno. cbn [forallb] in Hno. repeat rewrite andb_true_iff in Hno.
          destruct Hno as (Ha0 & Ha1 & Ha2 & Ha3 & Hdb & Hone & _).
          unfold pck_str. cbn [stmt_trace lower_nvvm_op flat_map app forallb].
          unfold is_iss_r. cbn [is_scx_r orb forallb pcr_AR pck_rp].
          assert (Hnd1 : nodupb [acc_slot_index pck_cfg sb it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [] | constructor]).
          rewrite !Nat.eqb_refl, Ha0, Ha1, Ha2, Ha3, Hdb, Hone, Hnd1, (pck_slot_in_stage _ it Hsb), Har.
          reflexivity.
        + (* NvvmWgmmaMmaAsyncFp16 *)
          cbn [pck_iss_okb] in Hok. repeat rewrite andb_true_iff in Hok.
          destruct Hok as (((Hs1 & Hs2) & Hne) & Har).
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold pck_str. cbn [stmt_trace lower_nvvm_op map forallb].
          unfold is_iss_r. cbn [is_scx_r orb forallb pcr_AR pck_rp].
          assert (Hnd2 : nodupb [acc_slot_index pck_cfg desc_a it; acc_slot_index pck_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pck_slot_neq_ob; [exact Hs1 | exact Hs2 | exact Hne | symmetry; exact E] | constructor; [intros [] | constructor]]).
          rewrite Nat.eqb_refl, Hnd2, (pck_slot_in_stage _ it Hs1), (pck_slot_in_stage _ it Hs2), Har.
          reflexivity.
        + (* NvvmWgmmaMmaAsyncFp8Fmt *)
          cbn [pck_iss_okb] in Hok. repeat rewrite andb_true_iff in Hok.
          destruct Hok as (((Hs1 & Hs2) & Hne) & Har).
          apply negb_true_iff, Nat.eqb_neq in Hne.
          unfold pck_str. cbn [stmt_trace lower_nvvm_op map forallb].
          unfold is_iss_r. cbn [is_scx_r orb forallb pcr_AR pck_rp].
          assert (Hnd2 : nodupb [acc_slot_index pck_cfg desc_a it; acc_slot_index pck_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pck_slot_neq_ob; [exact Hs1 | exact Hs2 | exact Hne | symmetry; exact E] | constructor; [intros [] | constructor]]).
          rewrite Nat.eqb_refl, Hnd2, (pck_slot_in_stage _ it Hs1), (pck_slot_in_stage _ it Hs2), Har.
          reflexivity.
      - (* AsyncSeq *)
        cbn [pck_iss_okb] in Hok. apply andb_prop in Hok as [H1 H2].
        unfold pck_str. cbn [stmt_trace]. rewrite forallb_app.
        change (stmt_trace pck_threads bo tc pck_cfg [c] el) with (pck_str bo tc c el).
        rewrite (IH1 _ H1), (IH2 _ H2). reflexivity.
    Qed.

    Lemma pck_tmas_trace_eq : forall bo tc it p ops,
      pck_tmas_okb ops = true ->
      pck_str bo tc n_cons true it p (async_seq (map AsyncNvvm ops)) =
      flat_map (fun s => [ActMbarTmaIssue n_cons (m_full (it mod R)) [s]])
        (pcr_stage_slots pck_rp (it mod R)).
    Proof.
      intros bo tc it p ops Hops. unfold pck_tmas_okb in Hops.
      apply andb_prop in Hops as [Hlen Hall]. apply Nat.eqb_eq in Hlen.
      cbn [pcr_stage_slots pck_rp].
      assert (Hgo : forall bs os q,
        length os = length bs ->
        (forall b, In b bs -> In b ob) ->
        forallb (fun bo0 => pck_tma_op_okb (fst bo0) (snd bo0)) (combine bs os) = true ->
        pck_str bo tc n_cons true it q (async_seq (map AsyncNvvm os)) =
        flat_map (fun s => [ActMbarTmaIssue n_cons (m_full (it mod R)) [s]]) (map (fun b => base b + it mod R) bs)).
      { clear Hlen Hall. induction bs as [|b bs IH]; intros [|op os] q Hl Hin Ha; try discriminate; [reflexivity|].
        cbn [combine forallb fst snd map] in Ha |- *. apply andb_prop in Ha as [Hop Ha].
        assert (Hseq : pck_str bo tc n_cons true it q (async_seq (AsyncNvvm op :: map AsyncNvvm os)) =
                       lower_nvvm_op pck_cfg [n_cons] true it op ++
                       pck_str bo tc n_cons true it (q ++ [1]) (async_seq (map AsyncNvvm os))).
        { unfold async_seq, pck_str; cbn [fold_right stmt_trace]; reflexivity. }
        rewrite Hseq.
        assert (Hone : lower_nvvm_op pck_cfg [n_cons] true it op =
                       [ActMbarTmaIssue n_cons (m_full (it mod R)) [base b + it mod R]]).
        { destruct op; cbn [pck_tma_op_okb] in Hop; try discriminate.
          - destruct multicast_mask; [discriminate|]. repeat rewrite andb_true_iff in Hop.
            destruct Hop as [[Hb Hs] Hm]. apply Nat.eqb_eq in Hb, Hs, Hm.
            cbn [lower_nvvm_op map]. f_equal. f_equal.
            + destruct mbar as [? mid]; cbn in Hm; subst mid.
              destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _).
              cbn [acc_mbar_index pck_cfg ring_spec_cfg]. unfold rs_mbar_index, m_full. cbn [mr_id]. rewrite Hmd; lia.
            + f_equal. destruct smem_slot as [? sb ss]; cbn in Hb, Hs; subst sb ss.
              destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _).
              cbn [acc_slot_index pck_cfg ring_spec_cfg]. unfold rs_slot_index. cbn [ssr_buf ssr_stage].
              rewrite Nat.add_0_r, (Hdep b (Hin b (or_introl eq_refl))). reflexivity.
          - repeat rewrite andb_true_iff in Hop. destruct Hop as [[Hb Hs] Hm]. apply Nat.eqb_eq in Hb, Hs, Hm.
            cbn [lower_nvvm_op map]. f_equal. f_equal.
            + destruct mbar as [? mid]; cbn in Hm; subst mid.
              destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _).
              cbn [acc_mbar_index pck_cfg ring_spec_cfg]. unfold rs_mbar_index, m_full. cbn [mr_id]. rewrite Hmd; lia.
            + f_equal. destruct smem_slot as [? sb ss]; cbn in Hb, Hs; subst sb ss.
              destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _).
              cbn [acc_slot_index pck_cfg ring_spec_cfg]. unfold rs_slot_index. cbn [ssr_buf ssr_stage].
              rewrite Nat.add_0_r, (Hdep b (Hin b (or_introl eq_refl))). reflexivity.
          - repeat rewrite andb_true_iff in Hop. destruct Hop as [[Hb Hs] Hm]. apply Nat.eqb_eq in Hb, Hs, Hm.
            cbn [lower_nvvm_op map]. f_equal. f_equal.
            + destruct mbar as [? mid]; cbn in Hm; subst mid.
              destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _).
              cbn [acc_mbar_index pck_cfg ring_spec_cfg]. unfold rs_mbar_index, m_full. cbn [mr_id]. rewrite Hmd; lia.
            + f_equal. destruct smem_slot as [? sb ss]; cbn in Hb, Hs; subst sb ss.
              destruct pck_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _).
              cbn [acc_slot_index pck_cfg ring_spec_cfg]. unfold rs_slot_index. cbn [ssr_buf ssr_stage].
              rewrite Nat.add_0_r, (Hdep b (Hin b (or_introl eq_refl))). reflexivity. }
        rewrite Hone. cbn [flat_map app]. f_equal.
        apply IH; [cbn [length] in Hl; lia | intros x Hx; apply Hin; right; exact Hx | exact Ha]. }
      apply Hgo; [exact Hlen | intros b Hb; exact Hb | exact Hall].
    Qed.

    Lemma flat_map_seq_shift : forall A (f : nat -> list A) n a b,
      flat_map (fun i => f (a + i)) (seq b n) = flat_map (fun i => f (a + b + i)) (seq 0 n).
    Proof.
      intros A f. induction n as [|n IH]; intros a b; [reflexivity|].
      cbn [seq flat_map]. f_equal; [f_equal; lia|].
      rewrite IH. rewrite (IH (a + b) 1). apply flat_map_ext. intros i. f_equal; lia.
    Qed.

    Lemma flat_map_grid : forall A (f : nat -> list A) C T,
      flat_map (fun t => flat_map (fun ck => f (t * C + ck)) (seq 0 C)) (seq 0 T) =
      flat_map f (seq 0 (T * C)).
    Proof.
      intros A f C. induction T as [|T IH]; [reflexivity|].
      rewrite seq_S, Nat.add_0_l, flat_map_app. cbn [flat_map]. rewrite app_nil_r, IH.
      replace (S T * C) with (T * C + C) by lia.
      rewrite seq_app, flat_map_app, Nat.add_0_l. f_equal.
      symmetry. transitivity (flat_map (fun i => f (0 + i)) (seq (T * C) C));
        [apply flat_map_ext; intros ck; f_equal; lia
        |rewrite flat_map_seq_shift; apply flat_map_ext; intros ck; f_equal; lia].
    Qed.

    Lemma flat_map_ext_in : forall A B (f g : A -> list B) l,
      (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
    Proof.
      intros A B f g l H. induction l as [|x l IH]; [reflexivity|].
      cbn [flat_map]. rewrite (H x (or_introl eq_refl)), IH; [reflexivity | intros y Hy; apply H; right; exact Hy].
    Qed.

    (** Absorb a prefix into the first item of a non-empty [flat_map (seq 0 n)]. *)
    Lemma flat_map_absorb_head : forall A (pre : list A) (f : nat -> list A) n,
      1 <= n ->
      pre ++ flat_map f (seq 0 n) =
      flat_map (fun i => (if i =? 0 then pre else []) ++ f i) (seq 0 n).
    Proof.
      intros A pre f [|n] Hn; [lia|]. cbn [seq flat_map]. rewrite app_assoc. f_equal.
      apply flat_map_ext_in. intros i Hi. apply in_seq in Hi.
      destruct (Nat.eqb_spec i 0); [lia | reflexivity].
    Qed.

    (** Absorb a suffix into the last item of a non-empty [flat_map (seq 0 n)]. *)
    Lemma flat_map_absorb_last : forall A (suf : list A) (f : nat -> list A) n,
      1 <= n ->
      flat_map f (seq 0 n) ++ suf =
      flat_map (fun i => f i ++ (if i =? n - 1 then suf else [])) (seq 0 n).
    Proof.
      intros A suf f [|n] Hn; [lia|].
      rewrite seq_S, Nat.add_0_l, !flat_map_app. cbn [flat_map]. rewrite !app_nil_r, <- app_assoc.
      f_equal.
      - apply flat_map_ext_in. intros i Hi. apply in_seq in Hi.
        replace (S n - 1) with n by lia.
        destruct (Nat.eqb_spec i n); [lia | rewrite app_nil_r; reflexivity].
      - replace (S n - 1) with n by lia. rewrite Nat.eqb_refl. reflexivity.
    Qed.

    (** Tile-level consumer equivalence helper *)
    Lemma pck_cons_tiles_eq : forall k bo tc T C c,
      1 <= C ->
      let drain := fun g => (g mod C =? C - 1) in
      let mk_cons := fun c0 g =>
        let t := g / C in let ck := g mod C in
        mk_pc_cons_chunk
          ((if g =? 0 then pck_str bo tc c0 false 0 [2] (pck_cons_pre k) else []) ++
           (if ck =? 0 then pck_str bo tc c0 false (t * C) [2; 0; t] (pck_cons_tile_pre k) else []) ++
           pck_str bo tc c0 false g [2; 1; t; ck] (pck_cons_chunk_pre k))
          (pck_str bo tc c0 false g [2; 3; t; ck] (pck_cons_chunk_rd k))
          (pck_str bo tc c0 false g [2; 4; t; ck] (pck_cons_chunk_iss k))
          (pck_str bo tc c0 false g [2; 5; t; ck] (pck_cons_chunk_mid k))
          (if ck =? C - 1 then [EpiSc (pck_str bo tc c0 false (t * C + C) [2; 8; t] (pck_cons_tile_epi k))] else []) in
      1 <= T ->
      flat_map (fun g => cons_chunk_acts pck_rp c g (has_prev_of drain g) (drain g) (mk_cons c g)) (seq 0 (T * C)) =
      pck_str bo tc c false 0 [2] (pck_cons_pre k) ++
      flat_map (fun t => pck_cons_tile_trace bo tc C c t k) (seq 0 T).
    Proof.
      intros k bo tc T C c HC drain mk_cons HT.
      rewrite <- flat_map_grid.
      rewrite (flat_map_absorb_head _ (pck_str bo tc c false 0 [2] (pck_cons_pre k)) _ T HT).
      apply flat_map_ext_in. intros t Ht.
      unfold pck_cons_tile_trace.
      rewrite !app_assoc.
      rewrite (flat_map_absorb_head _
        ((if t =? 0 then pck_str bo tc c false 0 [2] (pck_cons_pre k) else []) ++
         pck_str bo tc c false (t * C) [2; 0; t] (pck_cons_tile_pre k)) _ C HC).
      rewrite <- !app_assoc.
      rewrite (flat_map_absorb_last _
        ([ActWgmmaWait c 0] ++
         pck_str bo tc c false (t * C + C) [2; 7; t]
           (AsyncNvvm (NvvmMbarArriveStage (pck_last_tok k) (mk_mbar_ref R) (R - 1) None)) ++
         pck_str bo tc c false (t * C + C) [2; 8; t] (pck_cons_tile_epi k)) _ C HC).
      apply flat_map_ext_in. intros ck Hck. apply in_seq in Hck.
      set (g := t * C + ck).
      assert (Hdiv : g / C = t /\ g mod C = ck).
      { unfold g. replace (t * C + ck) with (ck + t * C) by lia.
        rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia. lia. }
      destruct Hdiv as [Hgt Hgck].
      assert (Hhp : has_prev_of drain g = negb (ck =? 0)).
      { clear Hgt Hgck. unfold has_prev_of, drain. destruct (Nat.eqb_spec g 0) as [Hg0|Hgnz].
        - assert (Hck0 : ck = 0) by lia. rewrite Hck0. reflexivity.
        - destruct (Nat.eqb_spec ck 0) as [Hck0|Hcknz].
          + assert (Ht1 : 1 <= t) by nia.
            replace (g - 1) with ((C - 1) + (t - 1) * C) by (unfold g; nia).
            rewrite Nat.Div0.mod_add, Nat.mod_small, Nat.eqb_refl by lia. reflexivity.
          + replace (g - 1) with ((ck - 1) + t * C) by (unfold g; nia).
            rewrite Nat.Div0.mod_add, Nat.mod_small by lia.
            destruct (Nat.eqb_spec (ck - 1) (C - 1)); [lia | reflexivity]. }
      unfold cons_chunk_acts, mk_cons. rewrite Hhp. unfold drain.
      rewrite Hgt, Hgck. cbn [pcc_pre pcc_rd pcc_iss pcc_mid pcc_epi pcc_epi_acts pcr_R pcr_read_mode pck_rp].
      assert (Hg0eq : (g =? 0) = (t =? 0) && (ck =? 0)).
      { clear Hgt Hgck Hhp. destruct (Nat.eqb_spec t 0), (Nat.eqb_spec ck 0); unfold g;
          try (replace (t * C + ck) with 0 by nia; reflexivity);
          apply Nat.eqb_neq; nia. }
      rewrite Hg0eq.
      assert (Htw :
        pck_str bo tc c false g [2; 2; t; ck]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (pck_cons_par k) (pck_ticks k))) =
        [ActMbarTryWait c (m_full (g mod R)) (Nat.odd (g / R)) false]).
      { unfold pck_str. cbn [stmt_trace lower_nvvm_op map]. rewrite pck_mbar_index_full, pck_parity_full. reflexivity. }
      rewrite Htw.
      assert (Hprev : negb (ck =? 0) = true ->
        pck_str bo tc c false g [2; 6; t; ck]
          (AsyncNvvm (NvvmMbarArriveStage (pck_prev_tok k) (mk_mbar_ref R) (R - 1) None)) =
        [ActMbarArrive c (m_empty pck_rp ((g - 1) mod R)) 1 false]).
      { intros Hcknz. apply negb_true_iff, Nat.eqb_neq in Hcknz.
        unfold pck_str. cbn [stmt_trace lower_nvvm_op map].
        rewrite pck_mbar_index_empty, pck_stage_prev_mod by lia. reflexivity. }
      assert (Hlast : (ck =? C - 1) = true ->
        pck_str bo tc c false (t * C + C) [2; 7; t]
          (AsyncNvvm (NvvmMbarArriveStage (pck_last_tok k) (mk_mbar_ref R) (R - 1) None)) =
        [ActMbarArrive c (m_empty pck_rp (g mod R)) 1 false]).
      { intros Hckl. apply Nat.eqb_eq in Hckl.
        unfold pck_str. cbn [stmt_trace lower_nvvm_op map].
        rewrite pck_mbar_index_empty, pck_stage_prev_mod by lia.
        replace (t * C + C - 1) with g by (unfold g; lia). reflexivity. }
      destruct (negb (ck =? 0)) eqn:Ehp; [rewrite (Hprev eq_refl)|];
        destruct (ck =? C - 1) eqn:Elast; [rewrite (Hlast eq_refl)| |rewrite (Hlast eq_refl)|];
        unfold pcc_epi_acts; cbn [pcc_epi flat_map epi_item_acts]; rewrite ?app_nil_r;
        destruct (ck =? 0) eqn:Eck0;
        try (rewrite Eck0 in Ehp; discriminate);
        rewrite ?andb_true_r, ?andb_false_r; rewrite <- !app_assoc; reflexivity.
    Qed.

    (** Tile-level producer equivalence helper *)
    Lemma pck_prod_tiles_eq : forall k bo tc T C,
      1 <= C -> pck_tmas_okb (pck_prod_tmas k) = true ->
      let mk_prod := fun g =>
        let t := g / C in let pk := g mod C in
        mk_pc_prod_chunk
          ((if g =? 0 then pck_str bo tc n_cons false 0 [1] (pck_prod_pre k) else []) ++
           (if pk =? 0 then pck_str bo tc n_cons true (t * C) [1; 0; t] (pck_prod_tile_pre k) else []) ++
           pck_str bo tc n_cons true g [1; 1; t; pk] (pck_prod_chunk_pre k))
          (pck_str bo tc n_cons true g [1; 3; t; pk] (pck_prod_chunk_mid k))
          (map (fun s => ([], s)) (pcr_stage_slots pck_rp (g mod R)))
          []
          (pck_str bo tc n_cons true g [1; 5; t; pk] (pck_prod_chunk_post k)) in
      1 <= T ->
      flat_map (fun g => prod_chunk_acts pck_rp g (mk_prod g)) (seq 0 (T * C)) =
      pck_str bo tc n_cons false 0 [1] (pck_prod_pre k) ++
      flat_map (fun t => pck_prod_tile_trace bo tc C t k) (seq 0 T).
    Proof.
      intros k bo tc T C HC Hptmas mk_prod HT.
      rewrite <- flat_map_grid.
      rewrite (flat_map_absorb_head _ (pck_str bo tc n_cons false 0 [1] (pck_prod_pre k)) _ T HT).
      apply flat_map_ext_in. intros t Ht.
      unfold pck_prod_tile_trace.
      rewrite app_assoc.
      rewrite (flat_map_absorb_head _
        ((if t =? 0 then pck_str bo tc n_cons false 0 [1] (pck_prod_pre k) else []) ++
         pck_str bo tc n_cons true (t * C) [1; 0; t] (pck_prod_tile_pre k)) _ C HC).
      apply flat_map_ext_in. intros pk Hpk. apply in_seq in Hpk.
      set (g := t * C + pk).
      assert (Hdiv : g / C = t /\ g mod C = pk).
      { unfold g. replace (t * C + pk) with (pk + t * C) by lia.
        rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia. lia. }
      destruct Hdiv as [Hgt Hgpk].
      unfold prod_chunk_acts, mk_prod. rewrite Hgt, Hgpk.
      cbn [ppc_pre ppc_mid ppc_tma ppc_conv ppc_post prod_role pcr_n_cons pcr_R pcr_conv_mode pck_rp].
      assert (Hg0eq : (g =? 0) = (t =? 0) && (pk =? 0)).
      { clear Hgt Hgpk. destruct (Nat.eqb_spec t 0), (Nat.eqb_spec pk 0); unfold g;
          try (replace (t * C + pk) with 0 by nia; reflexivity);
          apply Nat.eqb_neq; nia. }
      rewrite Hg0eq.
      assert (Htw :
        pck_str bo tc n_cons true g [1; 2; t; pk]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (pck_prod_par k) (pck_ticks k))) =
        [ActMbarTryWait n_cons (m_empty pck_rp (g mod R)) (negb (Nat.odd (g / R))) true]).
      { unfold pck_str. cbn [stmt_trace lower_nvvm_op map]. rewrite pck_mbar_index_empty, pck_parity_empty. reflexivity. }
      assert (Htx :
        pck_str bo tc n_cons true g [1; 4; t; pk]
          (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (pck_tx_ssa k) (pck_tx_bytes k)))
                    (async_seq (map AsyncNvvm (pck_prod_tmas k)))) =
        [ActMbarExpectTx n_cons (m_full (g mod R)) (length (pcr_stage_slots pck_rp (g mod R))) true] ++
        flat_map (fun s => [ActMbarTmaIssue n_cons (m_full (g mod R)) [s]]) (pcr_stage_slots pck_rp (g mod R))).
      { unfold pck_str. cbn [stmt_trace lower_nvvm_op map].
        rewrite pck_mbar_index_full, pck_tokens_full. f_equal.
        change (stmt_trace pck_threads bo tc pck_cfg [n_cons] true g ([1; 4; t; pk] ++ [1]) (async_seq (map AsyncNvvm (pck_prod_tmas k))))
          with (pck_str bo tc n_cons true g ([1; 4; t; pk] ++ [1]) (async_seq (map AsyncNvvm (pck_prod_tmas k)))).
        exact (pck_tmas_trace_eq bo tc g _ _ Hptmas). }
      rewrite Htw, Htx.
      assert (Hfm : flat_map (fun p => fst p ++ [ActMbarTmaIssue n_cons (m_full (g mod R)) [snd p]])
                      (map (fun s => ([], s)) (pcr_stage_slots pck_rp (g mod R))) =
                    flat_map (fun s => [ActMbarTmaIssue n_cons (m_full (g mod R)) [s]])
                      (pcr_stage_slots pck_rp (g mod R))).
      { clear. induction (pcr_stage_slots pck_rp (g mod R)) as [|s ss IH]; [reflexivity|].
        cbn [map flat_map fst snd app]. f_equal. exact IH. }
      rewrite Hfm.
      destruct (pk =? 0); rewrite ?andb_true_r, ?andb_false_r; rewrite <- !app_assoc; reflexivity.
    Qed.

    Theorem pck_okb_sound : forall k, pck_okb k = true ->
      forall bo tc T C, 1 <= C ->
        bridge_safe (pc_st0 pck_rp) (pck_trace bo tc T C k) /\
        thread_phased (pc_st0 pck_rp) (pck_trace bo tc T C k).
    Proof.
      intros k Hok bo tc T C HC.
      unfold pck_okb in Hok. repeat rewrite andb_true_iff in Hok.
      destruct Hok as ((((((((((((((((Hlay' & Hini) & Hppre) & Hptpre) & Hpcpre) & Hpcmid) & Hptmas) & Hpcpost) &
                        Hcpre) & Hctpre) & Hccpre) & Hccrd) & Hcciss) & Hccmid) & Hctepi) & Htpre) & Htpost).
      set (drain := fun g => (g mod C =? C - 1)).
      set (mk_prod := fun g =>
        let t := g / C in let pk := g mod C in
        mk_pc_prod_chunk
          ((if g =? 0 then pck_str bo tc n_cons false 0 [1] (pck_prod_pre k) else []) ++
           (if pk =? 0 then pck_str bo tc n_cons true (t * C) [1; 0; t] (pck_prod_tile_pre k) else []) ++
           pck_str bo tc n_cons true g [1; 1; t; pk] (pck_prod_chunk_pre k))
          (pck_str bo tc n_cons true g [1; 3; t; pk] (pck_prod_chunk_mid k))
          (map (fun s => ([], s)) (pcr_stage_slots pck_rp (g mod R)))
          []
          (pck_str bo tc n_cons true g [1; 5; t; pk] (pck_prod_chunk_post k))).
      set (mk_cons := fun c g =>
        let t := g / C in let ck := g mod C in
        mk_pc_cons_chunk
          ((if g =? 0 then pck_str bo tc c false 0 [2] (pck_cons_pre k) else []) ++
           (if ck =? 0 then pck_str bo tc c false (t * C) [2; 0; t] (pck_cons_tile_pre k) else []) ++
           pck_str bo tc c false g [2; 1; t; ck] (pck_cons_chunk_pre k))
          (pck_str bo tc c false g [2; 3; t; ck] (pck_cons_chunk_rd k))
          (pck_str bo tc c false g [2; 4; t; ck] (pck_cons_chunk_iss k))
          (pck_str bo tc c false g [2; 5; t; ck] (pck_cons_chunk_mid k))
          (if ck =? C - 1 then [EpiSc (pck_str bo tc c false (t * C + C) [2; 8; t] (pck_cons_tile_epi k))] else [])).
      set (P := mk_pc_program
        (T * C) drain
        (fun r => pck_str bo tc r false 0 [0; 0] (pck_init k))
        mk_prod mk_cons
        (fun r =>
          (if T =? 0 then
             (if r <? n_cons then pck_str bo tc r false 0 [2] (pck_cons_pre k)
              else pck_str bo tc n_cons false 0 [1] (pck_prod_pre k))
           else []) ++
          pck_str bo tc r false 0 [3; 0] (pck_tail_pre k))
        (fun r => pck_str bo tc r false 0 [3; 1] (pck_tail_post k))).
      assert (HPok : pc_program_ok pck_rp P).
      { unfold pc_program_ok, P; cbn [pcp_total pcp_drain pcp_init_pre pcp_prod pcp_cons pcp_tail_pre pcp_tail_post].
        split; [|split; [|split; [|split; [|split; [|split]]]]].
        - intros Hpos. unfold drain. destruct T as [|T']; [lia|].
          replace (S T' * C - 1) with ((C - 1) + T' * C) by nia.
          rewrite Nat.Div0.mod_add, Nat.mod_small by lia. apply Nat.eqb_refl.
        - intros r _. apply pck_sc_trace_ok; exact Hini.
        - intros g0 Hg. unfold prod_chunk_ok, mk_prod; cbn [ppc_pre ppc_mid ppc_tma ppc_conv ppc_post prod_role pcr_n_cons pcr_conv_mode pck_rp].
          repeat split.
          + rewrite !forallb_app, !andb_true_iff. repeat split.
            * destruct (g0 =? 0); [apply pck_sc_trace_ok; exact Hppre | reflexivity].
            * destruct (g0 mod C =? 0); [apply pck_sc_trace_ok; exact Hptpre | reflexivity].
            * apply pck_sc_trace_ok; exact Hpcpre.
          + apply pck_sc_trace_ok; exact Hpcmid.
          + rewrite map_map. cbn [snd]. apply map_id.
          + apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [s [<- _]]. reflexivity.
          + apply pck_sc_trace_ok; exact Hpcpost.
        - intros c g0 Hc Hg. unfold cons_chunk_ok, mk_cons; cbn [pcc_pre pcc_rd pcc_iss pcc_mid pcc_epi pcr_R pcr_AR pcr_read_mode pck_rp].
          assert (Hhp : has_prev_of drain g0 = negb (g0 mod C =? 0)).
          { unfold has_prev_of, drain. destruct (Nat.eqb_spec g0 0) as [->|Hgnz].
            - rewrite !Nat.Div0.mod_0_l. reflexivity.
            - pose proof (Nat.div_mod g0 C ltac:(lia)) as Hdm.
              pose proof (Nat.mod_upper_bound g0 C ltac:(lia)) as Hmb.
              destruct (Nat.eqb_spec (g0 mod C) 0) as [Hm0|Hmnz].
              + assert (Hgq : 1 <= g0 / C) by nia.
                replace (g0 - 1) with ((C - 1) + (g0 / C - 1) * C) by nia.
                rewrite Nat.Div0.mod_add, Nat.mod_small, Nat.eqb_refl by lia. reflexivity.
              + replace (g0 - 1) with ((g0 mod C - 1) + (g0 / C) * C) by nia.
                rewrite Nat.Div0.mod_add, Nat.mod_small by lia.
                destruct (Nat.eqb_spec (g0 mod C - 1) (C - 1)); [lia | reflexivity]. }
          rewrite Hhp. repeat split.
          + destruct (Nat.eqb_spec (g0 mod C) 0) as [Hm0|Hmnz]; cbn [negb].
            * rewrite !forallb_app, !andb_true_iff. repeat split.
              -- destruct (g0 =? 0); [apply pck_sc_trace_ok; exact Hcpre | reflexivity].
              -- apply pck_sc_trace_ok; exact Hctpre.
              -- pose proof (pck_scx_trace_ok bo tc c false g0 [2; 1; g0 / C; 0] _ Hccpre) as Hx.
                 apply forallb_forall; intros a Ha; rewrite Hm0 in Ha; rewrite forallb_forall in Hx; specialize (Hx a Ha).
                 destruct a; cbn [is_scx_r is_sc_r] in Hx |- *; try discriminate; apply andb_prop in Hx; tauto.
            * destruct (Nat.eqb_spec g0 0) as [->|Hgnz]; [rewrite Nat.Div0.mod_0_l in Hmnz; lia|].
              cbn [app]. apply pck_scx_trace_ok; exact Hccpre.
          + apply pck_rd_trace_ok; exact Hccrd.
          + apply pck_iss_trace_ok; exact Hcciss.
          + apply pck_scx_trace_ok; exact Hccmid.
          + unfold drain. destruct (g0 mod C =? C - 1); [|reflexivity].
            split; [constructor; [apply pck_sc_trace_ok; exact Hctepi | constructor] | cbn; lia].
        - intros c g1 g2 vs gen1 gen2 _ _ _ H1 _. unfold mk_cons in H1; cbn [pcc_epi] in H1.
          destruct (g1 mod C =? C - 1); [destruct H1 as [H1|[]]; discriminate H1 | destruct H1].
        - intros r Hr. rewrite forallb_app, andb_true_iff. split.
          + destruct (T =? 0); [|reflexivity].
            destruct (Nat.ltb_spec r n_cons); [apply pck_sc_trace_ok; exact Hcpre|].
            unfold n_roles in Hr; cbn [pcr_n_cons pck_rp] in Hr. assert (r = n_cons) by lia; subst r.
            apply pck_sc_trace_ok; exact Hppre.
          + apply pck_sc_trace_ok; exact Htpre.
        - intros r _. apply pck_sc_trace_ok; exact Htpost. }
      assert (Hext : forall r, pc_progs pck_rp P r = pck_trace bo tc T C k r).
      { intros r. unfold pc_progs, pck_trace, role_main_acts, P, n_roles;
          cbn [pcr_n_cons pcr_init_role pcr_trailing_bar pck_rp pcp_total pcp_drain pcp_init_pre pcp_prod pcp_cons pcp_tail_pre pcp_tail_post].
        destruct (Nat.ltb_spec r (S n_cons)) as [Hr|Hr]; [|reflexivity].
        f_equal. f_equal. f_equal.
        destruct (Nat.eqb_spec T 0) as [->|HTnz].
        - cbn [Nat.mul seq flat_map app]. destruct (r <? n_cons); rewrite !app_assoc, ?app_nil_r; reflexivity.
        - destruct (Nat.ltb_spec r n_cons) as [Hrc|Hrp].
          + unfold drain, mk_cons; cbn beta.
            pose proof (pck_cons_tiles_eq k bo tc T C r HC ltac:(lia)) as Hc. cbn zeta beta in Hc.
            rewrite Hc, <- !app_assoc. reflexivity.
          + unfold mk_prod; cbn beta.
            pose proof (pck_prod_tiles_eq k bo tc T C HC Hptmas ltac:(lia)) as Hp. cbn zeta beta in Hp.
            rewrite Hp, <- !app_assoc. reflexivity. }
      destruct (pc_program_sound pck_rp P pck_rp_wf HPok) as [Hsafe Hph].
      split; [eapply bridge_safe_ext; [exact Hext | exact Hsafe]
             |eapply thread_phased_ext; [exact Hext | exact Hph]].
    Qed.
  End Sound.

  (** ** Full decidable gate + soundness theorem *)
  Definition pck_gate (uc : list string) (sig : list (string * string)) (plan : smem_plan) (k : pckernel) : bool :=
    pck_okb k &&
    vk_ext_okb rs pck_threads uc sig plan (pck_prog n_cons R read_mode trailing_bar k).

  Theorem pck_gate_sound : forall uc sig plan k,
    pck_gate uc sig plan k = true ->
    forall bo tc T C, 1 <= C ->
      bridge_safe (pc_st0 pck_rp) (pck_trace bo tc T C k) /\
      thread_phased (pc_st0 pck_rp) (pck_trace bo tc T C k).
  Proof.
    intros uc sig plan k H bo tc T C HC. apply andb_prop in H as [Hk _].
    assert (Hlay : pck_lay_okb = true) by (unfold pck_okb in Hk; repeat rewrite andb_true_iff in Hk; tauto).
    exact (pck_okb_sound Hlay k Hk bo tc T C HC).
  Qed.

  (** ** Printed MLIR body *)
  Definition pck_op_pre (k : pckernel) (ind : string) (ctx : option string) (op : nvvm_op) : string :=
    match op with
    | NvvmMbarArriveStage tok _ _ _ =>
        if String.eqb tok (pck_last_tok k) then
          kernel_op_pre rs ind (Some (pck_cg k ++ "_out")%string) op
        else kernel_op_pre rs ind ctx op
    | _ => kernel_op_pre rs ind ctx op
    end.

  Definition pck_kernel_hook (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (k : pckernel) : async_print_hook :=
    let h := ext_kernel_hook rp rt rs in
    mk_async_print_hook (aph_slot h) (aph_slot_cl h) (aph_mbar h)
      (pck_op_pre k) (aph_loop_pre h) (aph_prim h) (aph_ty h) (aph_elem_gep h).

  Definition pck_print_body_la (la : string -> string) (rp : normalized_primitive -> option string)
      (rt : normalized_type -> option string) (plan : smem_plan) (ind : string) (k : pckernel) : string :=
    let prog := pck_print_prog n_cons R read_mode trailing_bar k in
    let vp := ext_validator_prog (pck_prog n_cons R read_mode trailing_bar k) in
    ext_preamble rs pck_threads plan ind vp prog ++
    print_async_mlir_stmt_with_la la (pck_kernel_hook rp rt k) None ind prog.

  Definition pck_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (plan : smem_plan) (ind : string) (k : pckernel) : string :=
    pck_print_body_la (fun _ => ""%string) rp rt plan ind k.
End PckCheck.
