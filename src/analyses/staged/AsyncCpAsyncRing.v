(** * Compositional Async GPU Staging Pipelines (KCert #1649, Phase 2 v2.1)

    Builds real structured [AsyncFor] + [AsyncRoleIf] + [AsyncBranchIf]
    composites matching KCert's anchor GEMM printers and proves UNIVERSAL
    (non-existential, [o <> ExecErr]) soundness theorems:
    1. [CpAsyncRing] with 2 representative SPMD roles ([RoleT0], [RoleT1],
       64 threads each, matching [Tf32MmaGemmPrinter.v]):
       - Real [AsyncFor] + [AsyncBranchIf %wfull (issue; commit) (Some commit)]
         + [wait_group (STAGES - 3)] + full-CTA [AsyncBarrier 0].
       - Proves universal [cp_async_ring_no_err] ([forall n o, ... -> o <> ExecErr])
         for all [STAGES >= 3] and all trip counts [n >= 0].
       - Proves [cex_cp_async_ring_missing_barrier]: deleting [AsyncBarrier 0]
         causes [ExecErr] because [RoleT1] reads what [RoleT0] copied without
         a barrier.
    2. [WgmmaTwoRing] with role split OUTSIDE the loop (matching
       [WgmmaWideGemmPrinter.v]):
       - Producer ([RoleProd], 1 thread, [elected = true]) runs its own
         [AsyncFor] loop over [pg = 0 .. total - 1] (up to [R] chunks ahead),
         using [try_wait.parity 1] on fresh phase [0] directly (no [%has_prev]).
       - Consumers ([RoleCons0], [RoleCons1], 128 threads each) run their own
         [AsyncFor] loop over [g = 0 .. total - 1], each reading its A half +
         all of B, arriving on empty mbarrier ([128 + 128 = 256]),
         [fence.proxy.async], named [bar.sync 1, 256], [wgmma.fence] +
         [wgmma.mma_async] + [commit] + [wait_group 1] + named [bar.sync 1, 256],
         and final [wait_group 0].
       - Proves universal [wgmma_two_ring_concurrent_no_err] under
         [exec_concurrent] ([forall o, ... -> o <> ExecErr]) across persistent
         tiles (including non-divisible [chunks mod R <> 0]). *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncProjection.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Generic Helper Lemmas over [EpochState] / [EpochStep] *)

Ltac split_and := repeat match goal with |- _ /\ _ => split end.

Ltac slia :=
  repeat match goal with
  | H : _ /\ _ |- _ => clear H
  | H : _ \/ _ |- _ => clear H
  | H : forall _, _ |- _ => clear H
  | H : exists _, _ |- _ => clear H
  | H : _ -> _ |- _ => clear H
  | H : _ = true |- _ => clear H
  | H : _ = false |- _ => clear H
  | H : _ = Some _ |- _ => clear H
  | H : _ = None |- _ => clear H
  | H : _ = [] |- _ => clear H
  | H : context [if _ then _ else _] |- _ => clear H
  end; lia.

Ltac split_conc :=
  split_and; try assumption;
  try match goal with
      | |- _ <= _ => slia
      | |- _ < _ => slia
      | |- _ -> _ < _ => intros ?; slia
      | |- _ -> _ = _ => intros ?; slia
      end.

Lemma async_check_some_proj : forall A (P : list epoch_state -> A) cfg roles el it s st st0 v,
  async_check cfg roles el it s st = Some st0 ->
  (match async_check cfg roles el it s st with Some x => P x | None => v end) = v ->
  P st0 = v.
Proof.
  intros A P cfg roles el it s st st0 v H Heq. rewrite H in Heq. exact Heq.
Qed.

Ltac check_proj E st0 :=
  match goal with
  | |- ?lhs = ?rhs =>
      let f := eval pattern st0 in lhs in
      match f with
      | ?P st0 =>
          apply (async_check_some_proj _ P _ _ _ _ _ _ st0 rhs E);
          vm_compute; reflexivity
      end
  end.

Lemma vc_happens_after_mono : forall vc1 vc2 r e,
  (forall r', vc1 r' <= vc2 r') ->
  vc_happens_after vc1 r e = true ->
  vc_happens_after vc2 r e = true.
Proof.
  intros vc1 vc2 r e Hle Hha.
  unfold vc_happens_after in *.
  apply Nat.leb_le in Hha. apply Nat.leb_le.
  specialize (Hle r). lia.
Qed.

Lemma slot_writer_hb_mono : forall vc1 vc2 sl,
  (forall r', vc1 r' <= vc2 r') ->
  slot_writer_happens_before vc1 sl = true ->
  slot_writer_happens_before vc2 sl = true.
Proof.
  intros vc1 vc2 sl Hle Hw.
  unfold slot_writer_happens_before in *.
  destruct (sl_writer sl) as [[wr we]|]; [|reflexivity].
  eapply vc_happens_after_mono; eauto.
Qed.

Lemma slot_has_visible_writer_mono : forall vc1 vc2 sl,
  (forall r', vc1 r' <= vc2 r') ->
  slot_has_visible_writer vc1 sl = true ->
  slot_has_visible_writer vc2 sl = true.
Proof.
  intros vc1 vc2 sl Hle Hw.
  unfold slot_has_visible_writer in *.
  destruct (sl_writer sl) as [[wr we]|]; [|discriminate].
  eapply vc_happens_after_mono; eauto.
Qed.

Lemma slot_readers_hb_mono : forall vc1 vc2 sl,
  (forall r', vc1 r' <= vc2 r') ->
  slot_readers_happen_before vc1 sl = true ->
  slot_readers_happen_before vc2 sl = true.
Proof.
  intros vc1 vc2 sl Hle Hr.
  unfold slot_readers_happen_before in *.
  rewrite forallb_forall in *.
  intros [rr re] Hin.
  specialize (Hr (rr, re) Hin). simpl in *.
  eapply vc_happens_after_mono; eauto.
Qed.

Lemma mbar_visible_mono : forall vc1 vc2 r mb,
  (forall r', vc1 r' <= vc2 r') ->
  mbar_visible_to vc1 r mb = true ->
  mbar_visible_to vc2 r mb = true.
Proof.
  intros vc1 vc2 r mb Hle Hv.
  unfold mbar_visible_to in *.
  destruct (Nat.eqb r (mb_init_role mb)); [reflexivity|].
  apply andb_prop in Hv as [Hf Hha].
  rewrite Hf. simpl.
  eapply vc_happens_after_mono; eauto.
Qed.

Lemma vc_inc_le : forall r vc r',
  vc r' <= vc_inc r vc r'.
Proof.
  intros r vc r'. unfold vc_inc.
  destruct (Nat.eqb_spec r' r); subst; lia.
Qed.

Lemma vc_join_le_l : forall vc1 vc2 r',
  vc1 r' <= vc_join vc1 vc2 r'.
Proof.
  intros vc1 vc2 r'. unfold vc_join. lia.
Qed.

Lemma vc_join_le_r : forall vc1 vc2 r',
  vc2 r' <= vc_join vc1 vc2 r'.
Proof.
  intros vc1 vc2 r'. unfold vc_join. lia.
Qed.

Lemma epoch_pair_add_hb : forall vc r e ps,
  e <= vc r ->
  forallb (fun '(rr, re) => vc_happens_after vc rr re) ps = true ->
  forallb (fun '(rr, re) => vc_happens_after vc rr re) (epoch_pair_add r e ps) = true.
Proof.
  intros vc r e ps He Hps.
  induction ps as [|[r' e'] rest IH]; simpl in *.
  - unfold vc_happens_after. rewrite andb_true_r. apply Nat.leb_le. exact He.
  - apply andb_prop in Hps as [H1 Hrest].
    destruct (Nat.eqb_spec r' r) as [->|Hne].
    + simpl. rewrite Hrest, andb_true_r.
      unfold vc_happens_after in *. apply Nat.leb_le in H1. apply Nat.leb_le. lia.
    + simpl. rewrite H1. simpl. apply IH. exact Hrest.
Qed.

Lemma nat_in_list_false_iff : forall x xs,
  nat_in_list x xs = false <-> ~ In x xs.
Proof.
  intros x xs. unfold nat_in_list.
  induction xs as [|y rest IH]; simpl.
  - split; [intros _ [] | intros _; reflexivity].
  - rewrite orb_false_iff, Nat.eqb_neq, IH.
    split; [intros [Hne Hni] [<- | Hin]; contradiction | intros H; split; intro; apply H; auto].
Qed.

Lemma fold_left_meta : forall A (f : epoch_state -> A -> epoch_state) xs st0 st,
  es_n_roles st0 = es_n_roles st ->
  es_n_slots st0 = es_n_slots st ->
  es_role_threads st0 = es_role_threads st ->
  (forall acc x,
     es_n_roles (f acc x) = es_n_roles acc /\
     es_n_slots (f acc x) = es_n_slots acc /\
     es_role_threads (f acc x) = es_role_threads acc) ->
  es_n_roles (fold_left f xs st0) = es_n_roles st /\
  es_n_slots (fold_left f xs st0) = es_n_slots st /\
  es_role_threads (fold_left f xs st0) = es_role_threads st.
Proof.
  intros A f xs st0 st H1 H2 H3 Hf.
  induction xs as [|x rest IH] in st0, H1, H2, H3 |- *; simpl.
  - repeat split; assumption.
  - destruct (Hf st0 x) as [G1 [G2 G3]].
    apply IH; congruence.
Qed.

Lemma epoch_step_preserves_meta : forall st act st',
  epoch_step st act = Some st' ->
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st.
Proof. exact epoch_step_shape. Qed.

Lemma epoch_step_outcome_ok_iff : forall st act st',
  epoch_step_outcome st act = StepOk st' <-> epoch_step st act = Some st'.
Proof.
  intros st act st'. rewrite epoch_step_outcome_compat.
  destruct (epoch_step_outcome st act); split; intro H; congruence.
Qed.

Lemma run_actions_preserves_meta : forall st acts st',
  run_actions st acts = Some st' ->
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st.
Proof.
  intros st acts. induction acts as [|a rest IH] in st |- *; intros st' Hr; simpl in Hr.
  - inversion Hr; subst; repeat split.
  - destruct (epoch_step st a) as [sm|] eqn:Es; [|discriminate].
    destruct (epoch_step_preserves_meta _ _ _ Es) as [A1 [A2 A3]].
    destruct (IH _ _ Hr) as [B1 [B2 B3]]. repeat split; congruence.
Qed.

Lemma exec_stmt_preserves_meta : forall cfg roles el it s st st',
  exec_stmt cfg roles el it s st (ExecOk st') ->
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st.
Proof.
  intros cfg roles el it s st st' H.
  remember (ExecOk st') as o eqn:Ho.
  induction H in st', Ho |- *; try discriminate;
    try (inversion Ho; subst; repeat split; fail).
  - subst. apply run_actions_preserves_meta with (acts := lower_prim_actions roles p).
    rewrite run_actions_outcome_compat, H. reflexivity.
  - subst. apply run_actions_preserves_meta with (acts := lower_nvvm_op cfg roles elected it op).
    rewrite run_actions_outcome_compat, H. reflexivity.
  - subst. apply run_actions_preserves_meta with (acts := map (fun r => ActGenericRead r (acc_slot_index cfg slot it)) roles).
    rewrite run_actions_outcome_compat, H. reflexivity.
  - subst. apply run_actions_preserves_meta with (acts := map (fun r => ActGenericWrite r (acc_slot_index cfg slot it)) roles).
    rewrite run_actions_outcome_compat, H. reflexivity.
  - subst. unfold exec_barrier_outcome in H.
    destruct (nat_list_eqb roles (seq 0 (es_n_roles st))); [|discriminate].
    destruct (epoch_step_outcome st (ActBarSync 0 roles (role_threads_sum st roles))) eqn:Eb; simpl in H; try discriminate.
    inversion H; subst. apply epoch_step_outcome_ok_iff in Eb.
    eapply epoch_step_preserves_meta; eauto.
  - destruct (IHexec_stmt1 st1 eq_refl) as [A1 [A2 A3]].
    destruct (IHexec_stmt2 st' Ho) as [B1 [B2 B3]]. repeat split; congruence.
  - eauto.
  - eauto.
  - eauto.
  - destruct (IHexec_stmt1 st1 eq_refl) as [A1 [A2 A3]].
    destruct (IHexec_stmt2 st' Ho) as [B1 [B2 B3]]. repeat split; congruence.
  - destruct (IHexec_stmt1 st1 eq_refl) as [A1 [A2 A3]].
    destruct (IHexec_stmt2 st' Ho) as [B1 [B2 B3]]. repeat split; congruence.
  - eauto.
  - eauto.
Qed.

Lemma mod_add_distinct : forall stages k a b,
  stages >= 3 ->
  a < stages ->
  b < stages ->
  a <> b ->
  (k + a) mod stages <> (k + b) mod stages.
Proof.
  intros stages k a b Hge Ha Hb Hne Heq.
  assert (H1 : ((k + a) mod stages + (stages - k mod stages)) mod stages = a).
  { rewrite Nat.Div0.add_mod_idemp_l.
    assert (Hkm : k mod stages < stages) by (apply Nat.mod_upper_bound; lia).
    assert (Hdiv : k = stages * (k / stages) + k mod stages) by (apply Nat.div_mod; lia).
    replace (k + a + (stages - k mod stages))
      with (a + (S (k / stages)) * stages) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Ha. }
  assert (H2 : ((k + b) mod stages + (stages - k mod stages)) mod stages = b).
  { rewrite Nat.Div0.add_mod_idemp_l.
    assert (Hkm : k mod stages < stages) by (apply Nat.mod_upper_bound; lia).
    assert (Hdiv : k = stages * (k / stages) + k mod stages) by (apply Nat.div_mod; lia).
    replace (k + b + (stages - k mod stages))
      with (b + (S (k / stages)) * stages) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Hb. }
  rewrite Heq in H1. congruence.
Qed.

Lemma bar_sync_apply_2_spec : forall st r0 r1,
  r0 <> r1 ->
  let st' := bar_sync_apply st [r0; r1] in
  let vc0 := vc_inc r0 (rs_vc (es_roles st r0)) in
  let vc1 := vc_inc r1 (rs_vc (es_roles st r1)) in
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st /\
  (forall s, es_slots st' s = es_slots st s) /\
  (forall m, es_mbars st' m = es_mbars st m) /\
  rs_vc (es_roles st' r0) = rs_vc (es_roles st' r1) /\
  (forall r', rs_vc (es_roles st' r0) r' = vc_join vc0 vc1 r') /\
  es_roles st' r0 = set_role_vc (es_roles st r0) (rs_vc (es_roles st' r0)) /\
  es_roles st' r1 = set_role_vc (es_roles st r1) (rs_vc (es_roles st' r1)) /\
  (forall r, r <> r0 -> r <> r1 -> es_roles st' r = es_roles st r).
Proof.
  intros st r0 r1 Hne st' vc0 vc1. unfold st', bar_sync_apply. cbn [fold_left].
  repeat split; try reflexivity.
  - rewrite upd_role_other by exact Hne. rewrite !upd_role_same. reflexivity.
  - intros r'. unfold vc_join, vc_empty, vc0, vc1. simpl.
    destruct (Nat.eqb_spec r0 r1); destruct (Nat.eqb_spec r1 r0); try lia.
    rewrite !Nat.eqb_refl. simpl. lia.
  - simpl. destruct (Nat.eqb_spec r0 r1); destruct (Nat.eqb_spec r1 r0); try lia.
    rewrite !Nat.eqb_refl. destruct (es_roles st r0); reflexivity.
  - simpl. destruct (Nat.eqb_spec r0 r1); destruct (Nat.eqb_spec r1 r0); try lia.
    rewrite !Nat.eqb_refl. destruct (es_roles st r1); reflexivity.
  - intros r H0 H1. repeat (rewrite upd_role_other by assumption). reflexivity.
Qed.

Lemma bar_sync_2_spec : forall st b r0 r1 th st',
  r0 <> r1 ->
  epoch_step st (ActBarSync b [r0; r1] th) = Some st' ->
  let vc0 := vc_inc r0 (rs_vc (es_roles st r0)) in
  let vc1 := vc_inc r1 (rs_vc (es_roles st r1)) in
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st /\
  (forall s, es_slots st' s = es_slots st s) /\
  (forall m, es_mbars st' m = es_mbars st m) /\
  rs_vc (es_roles st' r0) = rs_vc (es_roles st' r1) /\
  (forall r', rs_vc (es_roles st' r0) r' = vc_join vc0 vc1 r') /\
  es_roles st' r0 = set_role_vc (es_roles st r0) (rs_vc (es_roles st' r0)) /\
  es_roles st' r1 = set_role_vc (es_roles st r1) (rs_vc (es_roles st' r1)) /\
  (forall r, r <> r0 -> r <> r1 -> es_roles st' r = es_roles st r).
Proof.
  intros st b r0 r1 th st' Hne Hbar vc0 vc1.
  unfold epoch_step in Hbar. destruct (act_wf st _); [|discriminate].
  cbn [epoch_step_core] in Hbar. destruct (bar_ok st b [r0; r1] th); [|discriminate].
  injection Hbar as <-.
  pose proof (bar_sync_apply_2_spec (bar_bind st b [r0; r1] th) r0 r1 Hne) as H. cbv zeta in H.
  assert (E : es_roles (bar_bind st b [r0; r1] th) = es_roles st /\
    es_slots (bar_bind st b [r0; r1] th) = es_slots st /\
    es_mbars (bar_bind st b [r0; r1] th) = es_mbars st /\
    es_n_roles (bar_bind st b [r0; r1] th) = es_n_roles st /\
    es_n_slots (bar_bind st b [r0; r1] th) = es_n_slots st /\
    es_role_threads (bar_bind st b [r0; r1] th) = es_role_threads st)
    by (unfold bar_bind; destruct (es_bars st b); repeat split; reflexivity).
  destruct E as [E1 [E2 [E3 [E4 [E5 E6]]]]]. rewrite E1, E2, E3, E4, E5, E6 in H. exact H.
Qed.

(** * Part 1: [CpAsyncRing] with 2 Representative SPMD Roles ([RoleT0], [RoleT1]) *)

Section CpAsyncRing.
  Local Open Scope string_scope.

  Definition RoleT0 : role_id := 0%nat.
  Definition RoleT1 : role_id := 1%nat.

  Definition cp_async_threads (_ : role_id) : nat := 64%nat.

  Definition cp_async_init_state (stages : nat) : epoch_state :=
    init_epoch_state 2 (2 * stages) cp_async_threads.

  Definition cp_async_ring_cfg (stages : nat) : async_check_cfg :=
    mk_ring_cfg stages [RoleT0; RoleT1]
      (fun _ => 1%nat) (fun _ _ => false).

  (** Issue A (by [RoleT0]) and B (by [RoleT1]) for stage offset [s],
      then commit group on both roles. *)
  Definition cp_async_stage_issue (s : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncRoleIf "%is_t0" [RoleT0] false
          (AsyncNvvm (NvvmCpAsyncSharedGlobal (mk_smem_slot_ref 0 s) "%gptr_a" 16 "cg" None))
          (Some (AsyncNvvm (NvvmCpAsyncSharedGlobal (mk_smem_slot_ref 1 s) "%gptr_b" 16 "cg" None)));
        AsyncNvvm NvvmCpAsyncCommitGroup ].

  (** Prologue: initialize stage [stages - 1] (zero-fill so tail [else] branch
      never reads uninitialized SMEM), fill stages [0 .. stages - 2],
      wait [stages - 2], full-CTA [AsyncBarrier 0], and prefetch [ldmatrix]
      for stage 0 on BOTH roles. *)
  Definition cp_async_prologue (stages : nat) : async_mlir_stmt :=
    async_seq
      ([ AsyncRoleIf "%is_t0" [RoleT0] false
           (AsyncSmemStore "%zero" "%ptr_a_init" (mk_smem_slot_ref 0 (stages - 1)) 16)
           (Some (AsyncSmemStore "%zero" "%ptr_b_init" (mk_smem_slot_ref 1 (stages - 1)) 16)) ] ++
       map cp_async_stage_issue (seq 0 (stages - 1)) ++
       [ AsyncNvvm (NvvmCpAsyncWaitGroup (stages - 2));
         AsyncBarrier 0%N;
         AsyncNvvm (NvvmLdMatrix "%frag_a0" (mk_smem_slot_ref 0 0) 4 false);
         AsyncNvvm (NvvmLdMatrix "%frag_b0" (mk_smem_slot_ref 1 0) 4 true) ])%list.

  (** Main loop body (executed inside real [AsyncFor]):
      [mma.sync] -> [wait_group (STAGES - 3)] -> full-CTA [AsyncBarrier 0] ->
      [ldmatrix] prefetch for next window (BOTH roles read A and B!) ->
      [AsyncBranchIf %wfull (issue (STAGES - 1); commit) (Some commit)]. *)
  Definition cp_async_loop_body (stages : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmMmaSync "%acc_next" ["%a0"; "%a1"; "%a2"; "%a3"] ["%b0"; "%b1"]
                     ["%d0"; "%d1"; "%d2"; "%d3"] "m = 16, n = 8, k = 8" "tf32");
        AsyncNvvm (NvvmCpAsyncWaitGroup (stages - 3));
        AsyncBarrier 0%N;
        AsyncNvvm (NvvmLdMatrix "%frag_a" (mk_smem_slot_ref 0 1) 4 false);
        AsyncNvvm (NvvmLdMatrix "%frag_b" (mk_smem_slot_ref 1 1) 4 true);
        AsyncBranchIf "%wfull"
          (cp_async_stage_issue (stages - 1))
          (Some (AsyncNvvm NvvmCpAsyncCommitGroup)) ].

  (** Buggy loop body with [AsyncBarrier 0] deleted! *)
  Definition cp_async_loop_body_no_barrier (stages : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmMmaSync "%acc_next" ["%a0"; "%a1"; "%a2"; "%a3"] ["%b0"; "%b1"]
                     ["%d0"; "%d1"; "%d2"; "%d3"] "m = 16, n = 8, k = 8" "tf32");
        AsyncNvvm (NvvmCpAsyncWaitGroup (stages - 3));
        AsyncNvvm (NvvmLdMatrix "%frag_a" (mk_smem_slot_ref 0 1) 4 false);
        AsyncNvvm (NvvmLdMatrix "%frag_b" (mk_smem_slot_ref 1 1) 4 true);
        AsyncBranchIf "%wfull"
          (cp_async_stage_issue (stages - 1))
          (Some (AsyncNvvm NvvmCpAsyncCommitGroup)) ].

  (** Epilogue drain: wait all remaining [cp.async] groups, full-CTA barrier,
      final MMA. *)
  Definition cp_async_drain : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmCpAsyncWaitGroup 0);
        AsyncBarrier 0%N;
        AsyncNvvm (NvvmMmaSync "%acc_end" ["%a0"; "%a1"; "%a2"; "%a3"] ["%b0"; "%b1"]
                     ["%d0"; "%d1"; "%d2"; "%d3"] "m = 16, n = 8, k = 8" "tf32") ].

  (** Complete structured [CpAsyncRing] program with real [AsyncFor]. *)
  Definition cp_async_ring_program (stages : nat) : async_mlir_stmt :=
    async_seq
      [ cp_async_prologue stages;
        AsyncFor "%k" "%c0" "%K" "%c1" [] (cp_async_loop_body stages);
        cp_async_drain ].

End CpAsyncRing.

(** ** Universal Loop Soundness Proof & Missing-Barrier Counterexample for [CpAsyncRing] *)


(** Discharges [act_wf st a = true] for the two-role ring.  Local to the
    side goal it first harvests the shape facts ([es_n_roles], [es_n_slots],
    [es_role_threads]) of every state reached by a successful step in
    context, then reduces every role/slot bound to a linear fact (closed by
    [lia]) and a barrier thread count to the threads of the base state. *)
Ltac wf_harvest :=
  repeat match goal with
  | H : epoch_step _ _ = Some _ |- _ => apply epoch_step_preserves_meta in H as [? [? ?]]
  | H : run_actions _ _ = Some _ |- _ => apply run_actions_preserves_meta in H as [? [? ?]]
  end; subst.

(** Hook for client files to normalise state expressions first. *)
Ltac wf_pre := idtac.

Ltac wf_tac :=
  wf_pre; wf_harvest;
  unfold act_wf, roles_layout_ok;
  cbn [act_shape_ok forallb nodupb]; rewrite ?Nat.eqb_refl; unfold role_ok, slot_ok;
  cbn [es_n_roles es_n_slots es_role_threads upd_role upd_slot upd_mbar upd_bar init_epoch_state set_unfenced];
  cbv [RoleT0 RoleT1];
  repeat (apply andb_true_intro; split);
  first [ reflexivity
        | apply Nat.ltb_lt; lia
        | apply Nat.eqb_eq; unfold role_threads_sum;
          cbn [fold_right es_role_threads upd_role upd_slot upd_mbar upd_bar init_epoch_state set_unfenced];
          repeat match goal with
                 | H : es_role_threads ?A = _ |- context [es_role_threads ?A] => rewrite H
                 end;
          reflexivity
        | unfold layout_okb;
          repeat match goal with
                 | H : es_role_threads ?A = _ |- context [es_role_threads ?A] => rewrite H
                 end;
          repeat match goal with
                 | H : es_n_roles ?A = _ |- context [es_n_roles ?A] => rewrite H
                 end;
          reflexivity ].

(** Peels the [act_wf] guard off a successful step hypothesis. *)
Ltac uwf H :=
  let Hw := fresh "Hwf" in
  pose proof (epoch_step_wf _ _ _ H) as Hw;
  rewrite (epoch_step_unfold_wf _ _ Hw) in H; clear Hw; unfold epoch_step_core in H.

(** Peels the [act_wf] guard off a step hypothesis, proving it by [wf_tac]. *)
Ltac uwfN H :=
  rewrite epoch_step_unfold_wf in H by wf_tac; unfold epoch_step_core in H.

(** Replaces every (binder-free) [epoch_step X a] in the goal by
    [epoch_step_core X a], discharging [act_wf] with [wf_tac]. *)
Ltac ew :=
  repeat match goal with
  | |- context [epoch_step ?X ?a] =>
      rewrite (epoch_step_unfold_wf X a) by wf_tac; cbn [epoch_step_core]
  end.

Ltac ewH H :=
  repeat match type of H with
  | context [epoch_step ?X ?a] =>
      rewrite (epoch_step_unfold_wf X a) in H by wf_tac; cbn [epoch_step_core] in H
  end.

Section CpAsyncRingProof.

  (** A singleton [async_check] result pins down the outcome exactly. *)
  Lemma async_check_single : forall cfg roles el it s st st1 o,
    async_check cfg roles el it s st = Some [st1] ->
    exec_stmt cfg roles el it s st o ->
    o = ExecOk st1.
  Proof.
    intros cfg roles el it s st st1 o Hchk Hx.
    destruct (async_check_sound cfg s roles el it st [st1] Hchk o Hx)
      as [st' [-> [<- | []]]].
    reflexivity.
  Qed.

  Definition cp_slot_role (stages s : nat) : role_id :=
    if s <? stages then RoleT0 else RoleT1.

  Definition cp_slot_stage_of (stages s : nat) : nat :=
    s mod stages.

  Definition cp_slot_in_window (stages k s : nat) : Prop :=
    exists j, j < stages - 2 /\ s mod stages = (k + 1 + j) mod stages.

  (** Per-queue entry shape: entry [j] for [RoleT0] is either [[(k+1+j) mod stages]]
      (if [%wfull] was true) or [[]] (if [%wfull] was false); similarly for [RoleT1]. *)
  Definition cp_queue_valid (stages k : nat) (r : role_id) (q : list (list slot_id)) : Prop :=
    length q = stages - 2 /\
    forall j, j < stages - 2 ->
      let stg := (k + 1 + j) mod stages in
      let sid := if Nat.eqb r RoleT0 then stg else stages + stg in
      nth j q [] = [sid] \/ nth j q [] = [].

  Definition cp_slot_ready (vc : vclock) (sl : slot_record) : Prop :=
    sl_owner sl = OwnerNone /\
    proxy_generic_ok (sl_proxy sl) = true /\
    slot_has_visible_writer vc sl = true /\
    slot_readers_happen_before vc sl = true.

  (** Universal loop invariant for 2-role [CpAsyncRing] covering BOTH branches
      of [AsyncBranchIf %wfull]. *)
  (** *** Shape and barrier-record facts for the two-role ring (new core:
      warp-aligned layout and first-use barrier binding). *)
  Definition cp_bar0 (st : epoch_state) : Prop :=
    es_bars st 0 = None \/ es_bars st 0 = Some ([RoleT0; RoleT1], 128).

  Lemma cp_lay : forall st, es_n_roles st = 2 -> es_role_threads st = cp_async_threads ->
    roles_layout_ok st = true.
  Proof. intros st H1 H2. unfold roles_layout_ok. rewrite H1, H2. reflexivity. Qed.

  Definition cp_nobar (a : epoch_action) : bool :=
    match a with ActBarSync _ _ _ => false | _ => true end.

  Lemma cp_step_bars_nobar : forall st a st',
    epoch_step st a = Some st' -> cp_nobar a = true -> es_bars st' = es_bars st.
  Proof.
    intros st a st' H Hn. apply (epoch_step_bars_nonbar _ _ _ H).
    intros b ps n ->. discriminate.
  Qed.

  Lemma cp_run_bars_nobar : forall acts st st',
    run_actions st acts = Some st' -> forallb cp_nobar acts = true -> es_bars st' = es_bars st.
  Proof.
    induction acts as [|a rest IH]; intros st st' H Hn; simpl in H.
    - injection H as <-. reflexivity.
    - simpl in Hn. apply andb_prop in Hn as [Ha Hr].
      destruct (epoch_step st a) as [sm|] eqn:Es; [|discriminate].
      rewrite (IH _ _ H Hr). exact (cp_step_bars_nobar _ _ _ Es Ha).
  Qed.

  Lemma cp_bar0_step : forall st a st',
    epoch_step st a = Some st' -> cp_nobar a = true -> cp_bar0 st -> cp_bar0 st'.
  Proof. intros st a st' H Hn. unfold cp_bar0. rewrite (cp_step_bars_nobar _ _ _ H Hn). tauto. Qed.

  Lemma cp_bar_step_some : forall st,
    es_n_roles st = 2 -> es_role_threads st = cp_async_threads -> cp_bar0 st ->
    exists st', epoch_step st (ActBarSync 0 [RoleT0; RoleT1] (role_threads_sum st [RoleT0; RoleT1]))
                  = Some st' /\ es_bars st' 0 = Some ([RoleT0; RoleT1], 128).
  Proof.
    intros st Hn Ht Hb.
    assert (Hs : role_threads_sum st [RoleT0; RoleT1] = 128)
      by (unfold role_threads_sum; cbn [fold_right]; rewrite Ht; reflexivity).
    rewrite Hs.
    assert (Hwf : act_wf st (ActBarSync 0 [RoleT0; RoleT1] 128) = true).
    { unfold act_wf. rewrite (cp_lay st Hn Ht). cbn [andb act_shape_ok].
      unfold role_ok. rewrite Hn. rewrite Hs. reflexivity. }
    destruct Hb as [Hb | Hb].
    - eexists. split; [exact (epoch_step_bar_fresh _ _ _ _ Hwf Hb)|].
      unfold bar_sync_apply. cbn [fold_left].
      unfold upd_role. cbn [es_bars]. unfold upd_bar. cbn [es_bars]. reflexivity.
    - eexists. split; [exact (epoch_step_bar_bound_same _ _ _ _ Hwf Hb)|].
      unfold bar_sync_apply. cbn [fold_left]. unfold upd_role. cbn [es_bars]. exact Hb.
  Qed.

  (** Shape/barrier facts of a state reached by the explicit step chain. *)
  Ltac cp_bars_harvest :=
    repeat match goal with
    | H : epoch_step _ (ActBarSync _ _ _) = Some _ |- _ => clear H
    | H : epoch_step _ _ = Some _ |- _ =>
        apply cp_step_bars_nobar in H; [|reflexivity]
    | H : run_actions _ _ = Some _ |- _ =>
        apply cp_run_bars_nobar in H; [|reflexivity]
    end.

  Definition cp_async_ring_inv (stages k : nat) (st : epoch_state) : Prop :=
    let vc_all := vc_join (rs_vc (es_roles st RoleT0)) (rs_vc (es_roles st RoleT1)) in
    es_role_threads st = cp_async_threads /\
    cp_bar0 st /\
    es_n_roles st = 2 /\
    es_n_slots st = 2 * stages /\
    rs_cp_pending (es_roles st RoleT0) = [] /\
    rs_cp_pending (es_roles st RoleT1) = [] /\
    cp_queue_valid stages k RoleT0 (rs_cp_queue (es_roles st RoleT0)) /\
    cp_queue_valid stages k RoleT1 (rs_cp_queue (es_roles st RoleT1)) /\
    (forall s, s < 2 * stages ->
       slot_writer_happens_before vc_all (es_slots st s) = true /\
       slot_readers_happen_before vc_all (es_slots st s) = true /\
       (forall j, j < stages - 2 ->
          s mod stages = (k + 1 + j) mod stages ->
          let r := cp_slot_role stages s in
          (nth j (rs_cp_queue (es_roles st r)) [] = [s] ->
             sl_owner (es_slots st s) = OwnerCpAsync r) /\
          (nth j (rs_cp_queue (es_roles st r)) [] = [] ->
             cp_slot_ready vc_all (es_slots st s))) /\
       (~ cp_slot_in_window stages k s ->
          cp_slot_ready vc_all (es_slots st s))).

  Lemma slot_mod_a : forall stages stg,
    stages > 0 -> stg < stages -> stg mod stages = stg.
  Proof. intros; apply Nat.mod_small; assumption. Qed.

  Lemma slot_mod_b : forall stages stg,
    stages > 0 -> stg < stages -> (stages + stg) mod stages = stg.
  Proof.
    intros stages stg Hp Hl.
    replace (stages + stg) with (stg + 1 * stages) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small. exact Hl.
  Qed.

  Lemma in_concat_skipn1_not_head : forall stages k r q sid,
    stages >= 3 ->
    cp_queue_valid stages k r q ->
    sid = (if Nat.eqb r RoleT0 then (k + 1) mod stages else stages + (k + 1) mod stages) ->
    nat_in_list sid (concat (skipn 1 q)) = false.
  Proof.
    intros stages k r q sid Hge [Hlen Hq] Hsid.
    apply nat_in_list_false_iff. intros Hin.
    apply in_concat in Hin as [g [Hg Hx]].
    apply In_nth with (d := []) in Hg as [i [Hi Hgi]].
    rewrite length_skipn in Hi.
    rewrite nth_skipn in Hgi.
    assert (Hi1 : 1 + i < stages - 2) by lia.
    specialize (Hq (1 + i) Hi1). rewrite Hgi in Hq.
    destruct Hq as [Heq | Heq]; rewrite Heq in Hx; [|inversion Hx].
    simpl in Hx. destruct Hx as [Hx | []]. subst sid.
    assert (Hmod : (k + 1) mod stages = (k + 1 + (1 + i)) mod stages).
    { destruct (Nat.eqb r RoleT0); [symmetry; exact Hx | apply Nat.add_cancel_l in Hx; symmetry; exact Hx]. }
    replace (k + 1 + (1 + i)) with (k + (2 + i)) in Hmod by lia.
    eapply (mod_add_distinct stages k 1 (2 + i)); try lia; exact Hmod.
  Qed.

  Lemma cp_wait_retire_one : forall stages k r st,
    stages >= 3 ->
    r < es_n_roles st ->
    rs_cp_pending (es_roles st r) = [] ->
    cp_queue_valid stages k r (rs_cp_queue (es_roles st r)) ->
    let stg1 := (k + 1) mod stages in
    let sid := if Nat.eqb r RoleT0 then stg1 else stages + stg1 in
    let q := rs_cp_queue (es_roles st r) in
    (nth 0 q [] = [sid] -> sl_owner (es_slots st sid) = OwnerCpAsync r) ->
    roles_layout_ok st = true ->
    exists st',
      epoch_step st (ActCpAsyncWait r (stages - 3)) = Some st' /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      rs_cp_pending (es_roles st' r) = [] /\
      rs_cp_queue (es_roles st' r) = skipn 1 q /\
      rs_vc (es_roles st' r) = vc_inc r (rs_vc (es_roles st r)) /\
      (forall r', r' <> r -> es_roles st' r' = es_roles st r') /\
      (nth 0 q [] = [sid] ->
         es_slots st' sid =
           mk_slot_record (Some (r, S (rs_vc (es_roles st r) r))) [] VisGeneric OwnerNone) /\
      (nth 0 q [] = [] -> es_slots st' sid = es_slots st sid) /\
      (forall s, s <> sid -> es_slots st' s = es_slots st s).
  Proof.
    intros stages k r st Hge Hr Hpend Hqv stg1 sid q Hown Hlay.
    destruct Hqv as [Hlen Hq].
    rewrite epoch_step_unfold_wf
      by (unfold act_wf; rewrite Hlay; cbn [andb act_shape_ok role_ok]; apply Nat.ltb_lt; exact Hr).
    unfold epoch_step_core. fold q in Hlen, Hq |- *.
    replace (length q - (stages - 3)) with 1 by lia.
    assert (Hq_hd : firstn 1 q = [nth 0 q []]).
    { destruct q as [|h t]; simpl in *; [lia | reflexivity]. }
    rewrite Hq_hd, Hpend. cbn [concat app].
    rewrite app_nil_r.
    destruct (Hq 0 ltac:(lia)) as [H0 | H0];
      replace (k + 1 + 0) with (k + 1) in H0 by lia;
      fold stg1 sid in H0; rewrite H0.
    - cbn [concat fold_left].
      assert (Hni : nat_in_list sid (concat (skipn 1 q)) = false).
      { eapply in_concat_skipn1_not_head; [exact Hge | split; [exact Hlen | exact Hq] | reflexivity]. }
      rewrite Hni. cbn [es_slots upd_role set_unfenced].
      rewrite (Hown H0), Nat.eqb_refl.
      eexists. repeat split; try reflexivity.
      + cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same. reflexivity.
      + cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same. reflexivity.
      + cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same. reflexivity.
      + intros r' Hne. cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_other by exact Hne. reflexivity.
      + intros _. rewrite upd_slot_same, vc_inc_same. reflexivity.
      + intros Hc. discriminate.
      + intros s Hne. rewrite upd_slot_other by exact Hne. reflexivity.
    - cbn [concat fold_left].
      eexists. repeat split; try reflexivity.
      + rewrite upd_role_same. reflexivity.
      + rewrite upd_role_same. reflexivity.
      + rewrite upd_role_same. reflexivity.
      + intros r' Hne. rewrite upd_role_other by exact Hne. reflexivity.
      + intros Hc. discriminate.
  Qed.

  Lemma cp_async_loop_body_preserves_inv : forall stages k st o,
    stages >= 3 ->
    cp_async_ring_inv stages k st ->
    exec_stmt (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
      (cp_async_loop_body stages) st o ->
    o <> ExecErr /\ (forall st', o = ExecOk st' -> cp_async_ring_inv stages (S k) st').
  Proof.
    intros stages k st o Hge Hinv Hexec.
    destruct Hinv as [Hth [Hb0 [Hnroles [Hnslots [Hp0 [Hp1 [Hq0 [Hq1 Hslots]]]]]]]].
    set (vc_all := vc_join (rs_vc (es_roles st RoleT0)) (rs_vc (es_roles st RoleT1))).
    set (stg1 := (k + 1) mod stages).
    set (stg_last := (k + (stages - 1)) mod stages).
    assert (Hstg1_lt : stg1 < stages) by (apply Nat.mod_upper_bound; lia).
    assert (Hstgl_lt : stg_last < stages) by (apply Nat.mod_upper_bound; lia).

    (* Helper for slot ownership at head of queue *)
    assert (Hown0 : nth 0 (rs_cp_queue (es_roles st RoleT0)) [] = [stg1] ->
                    sl_owner (es_slots st stg1) = OwnerCpAsync RoleT0).
    { intros H0. destruct (Hslots stg1 ltac:(lia)) as [_ [_ [Hin _]]].
      assert (Hm : stg1 mod stages = (k + 1 + 0) mod stages).
      { rewrite slot_mod_a by lia. unfold stg1. f_equal. lia. }
      destruct (Hin 0 ltac:(lia) Hm) as [Hins _].
      unfold cp_slot_role in Hins.
      assert (Hltb : (stg1 <? stages) = true) by (apply Nat.ltb_lt; lia).
      rewrite Hltb in Hins. apply Hins. exact H0. }
    assert (Hown1 : nth 0 (rs_cp_queue (es_roles st RoleT1)) [] = [stages + stg1] ->
                    sl_owner (es_slots st (stages + stg1)) = OwnerCpAsync RoleT1).
    { intros H1. destruct (Hslots (stages + stg1) ltac:(lia)) as [_ [_ [Hin _]]].
      assert (Hm : (stages + stg1) mod stages = (k + 1 + 0) mod stages).
      { rewrite slot_mod_b by lia. unfold stg1. f_equal. lia. }
      destruct (Hin 0 ltac:(lia) Hm) as [Hins _].
      unfold cp_slot_role in Hins.
      assert (Hltb : (stages + stg1 <? stages) = false) by (apply Nat.ltb_ge; lia).
      rewrite Hltb in Hins. apply Hins. exact H1. }

    (* Step 1: wait_group (stages - 3) on RoleT0 then RoleT1 *)
    destruct (cp_wait_retire_one stages k RoleT0 st Hge ltac:(rewrite Hnroles; cbv; lia) Hp0 Hq0 Hown0 ltac:(apply cp_lay; assumption))
      as [st1a [Hw0 [Hnra [Hnsa [Hp0a [Hq0a [Hvc0a [Hoth0a [Hsl0a_y [Hsl0a_n Hsl0a_o]]]]]]]]]].
    cbn [RoleT0 RoleT1 Nat.eqb] in Hsl0a_y, Hsl0a_n, Hsl0a_o; fold stg1 in Hsl0a_y, Hsl0a_n, Hsl0a_o.
    assert (Hp1a : rs_cp_pending (es_roles st1a RoleT1) = [])
      by (rewrite Hoth0a by discriminate; exact Hp1).
    assert (Hq1a : cp_queue_valid stages k RoleT1 (rs_cp_queue (es_roles st1a RoleT1)))
      by (rewrite Hoth0a by discriminate; exact Hq1).
    assert (Hown1a : nth 0 (rs_cp_queue (es_roles st1a RoleT1)) [] = [stages + stg1] ->
                     sl_owner (es_slots st1a (stages + stg1)) = OwnerCpAsync RoleT1).
    { rewrite Hoth0a by discriminate. rewrite Hsl0a_o by lia. exact Hown1. }
    destruct (cp_wait_retire_one stages k RoleT1 st1a Hge ltac:(rewrite Hnra, Hnroles; cbv; lia) Hp1a Hq1a Hown1a
        ltac:(rewrite (epoch_step_layout _ _ _ Hw0); apply cp_lay; assumption))
      as [st1 [Hw1 [Hnr1 [Hns1 [Hp1b [Hq1b [Hvc1b [Hoth1b [Hsl1b_y [Hsl1b_n Hsl1b_o]]]]]]]]]].
    cbn [RoleT0 RoleT1 Nat.eqb] in Hsl1b_y, Hsl1b_n, Hsl1b_o; fold stg1 in Hsl1b_y, Hsl1b_n, Hsl1b_o.

    (* Step 2: full-CTA AsyncBarrier 0 on [RoleT0; RoleT1] *)
    assert (Hth1 : es_role_threads st1 = cp_async_threads).
    { destruct (epoch_step_preserves_meta _ _ _ Hw0) as [_ [_ T0]].
      destruct (epoch_step_preserves_meta _ _ _ Hw1) as [_ [_ T1]]. congruence. }
    assert (Hb1 : cp_bar0 st1)
      by (eapply cp_bar0_step; [exact Hw1 | reflexivity |];
          eapply cp_bar0_step; [exact Hw0 | reflexivity | exact Hb0]).
    destruct (cp_bar_step_some st1 ltac:(lia) Hth1 Hb1) as [st2 [Hbar Hbars2]].
    assert (Hbar_out : exec_barrier_outcome st1 [RoleT0; RoleT1] 0%N = ExecOk st2).
    { unfold exec_barrier_outcome. rewrite Hnr1, Hnra, Hnroles.
      cbn [nat_list_eqb seq RoleT0 RoleT1 Nat.eqb andb N.to_nat].
      rewrite (proj2 (epoch_step_outcome_ok_iff _ _ _) Hbar). reflexivity. }
    destruct (bar_sync_2_spec st1 0 RoleT0 RoleT1 _ st2 ltac:(discriminate) Hbar)
      as [Hnr2 [Hns2 [_ [Hst2_sl [_ [Hbar_vc_eq [Hbar_vc_pt [Hst2_r0 [Hst2_r1 _]]]]]]]]].
    assert (Hbar_meta : es_n_roles st2 = 2 /\ es_n_slots st2 = 2 * stages) by lia.
    set (vc2 := rs_vc (es_roles st2 RoleT0)).
    assert (Hvc_all_le_vc2 : forall r', vc_all r' <= vc2 r').
    { intros r'. unfold vc2, vc_all. rewrite Hbar_vc_pt.
      rewrite Hoth1b by discriminate. rewrite Hvc0a, Hvc1b, Hoth0a by discriminate.
      unfold vc_join.
      pose proof (vc_inc_le RoleT0 (rs_vc (es_roles st RoleT0)) r').
      pose proof (vc_inc_le RoleT1 (rs_vc (es_roles st RoleT1)) r').
      pose proof (vc_inc_le RoleT0 (vc_inc RoleT0 (rs_vc (es_roles st RoleT0))) r').
      pose proof (vc_inc_le RoleT1 (vc_inc RoleT1 (rs_vc (es_roles st RoleT1))) r').
      lia. }
    assert (Hvc1_r0_le : rs_vc (es_roles st1 RoleT0) RoleT0 <= vc2 RoleT0).
    { unfold vc2. rewrite Hbar_vc_pt. unfold vc_join.
      pose proof (vc_inc_le RoleT0 (rs_vc (es_roles st1 RoleT0)) RoleT0). lia. }
    assert (Hvc1_r1_le : rs_vc (es_roles st1 RoleT1) RoleT1 <= vc2 RoleT1).
    { unfold vc2. rewrite Hbar_vc_pt. unfold vc_join.
      pose proof (vc_inc_le RoleT1 (rs_vc (es_roles st1 RoleT1)) RoleT1). lia. }
    assert (Hst2_p0 : rs_cp_pending (es_roles st2 RoleT0) = []).
    { rewrite Hst2_r0. simpl. rewrite Hoth1b by discriminate. exact Hp0a. }
    assert (Hst2_p1 : rs_cp_pending (es_roles st2 RoleT1) = []).
    { rewrite Hst2_r1. simpl. exact Hp1b. }
    assert (Hst2_q0 : rs_cp_queue (es_roles st2 RoleT0) = skipn 1 (rs_cp_queue (es_roles st RoleT0))).
    { rewrite Hst2_r0. simpl. rewrite Hoth1b by discriminate. exact Hq0a. }
    assert (Hst2_q1 : rs_cp_queue (es_roles st2 RoleT1) = skipn 1 (rs_cp_queue (es_roles st RoleT1))).
    { rewrite Hst2_r1. simpl. rewrite Hq1b, Hoth0a by discriminate. reflexivity. }

    (* Slots stg1 and stages + stg1 are both ready in st2 under vc2! *)
    assert (Hready_a : cp_slot_ready vc2 (es_slots st2 stg1)).
    { rewrite Hst2_sl, Hsl1b_o by lia.
      destruct Hq0 as [_ Hq0'].
      destruct (Hq0' 0 ltac:(lia)) as [H0 | H0];
        replace (k + 1 + 0) with (k + 1) in H0 by lia; fold stg1 in H0.
      - rewrite (Hsl0a_y H0). repeat split; simpl; try reflexivity.
        unfold vc_happens_after. apply Nat.leb_le.
        rewrite Hoth1b in Hvc1_r0_le by discriminate.
        rewrite Hvc0a, vc_inc_same in Hvc1_r0_le. exact Hvc1_r0_le.
      - rewrite (Hsl0a_n H0).
        destruct (Hslots stg1 ltac:(lia)) as [_ [_ [Hin _]]].
        assert (Hm : stg1 mod stages = (k + 1 + 0) mod stages)
          by (rewrite slot_mod_a by lia; unfold stg1; f_equal; lia).
        destruct (Hin 0 ltac:(lia) Hm) as [_ Hr].
        unfold cp_slot_role in Hr.
        assert (Hltb : (stg1 <? stages) = true) by (apply Nat.ltb_lt; lia).
        rewrite Hltb in Hr.
        destruct (Hr H0) as [R1 [R2 [R3 R4]]].
        repeat split; [exact R1 | exact R2
                      | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_vc2 | exact R3]
                      | eapply slot_readers_hb_mono; [exact Hvc_all_le_vc2 | exact R4]]. }
    assert (Hready_b : cp_slot_ready vc2 (es_slots st2 (stages + stg1))).
    { rewrite Hst2_sl.
      destruct Hq1 as [_ Hq1'].
      destruct (Hq1' 0 ltac:(lia)) as [H1 | H1];
        replace (k + 1 + 0) with (k + 1) in H1 by lia; fold stg1 in H1.
      - assert (H1a : nth 0 (rs_cp_queue (es_roles st1a RoleT1)) [] = [stages + stg1])
          by (rewrite Hoth0a by discriminate; exact H1).
        rewrite (Hsl1b_y H1a). repeat split; simpl; try reflexivity.
        unfold vc_happens_after. apply Nat.leb_le.
        rewrite Hvc1b, vc_inc_same in Hvc1_r1_le. exact Hvc1_r1_le.
      - assert (H1a : nth 0 (rs_cp_queue (es_roles st1a RoleT1)) [] = [])
          by (rewrite Hoth0a by discriminate; exact H1).
        rewrite (Hsl1b_n H1a), Hsl0a_o by lia.
        destruct (Hslots (stages + stg1) ltac:(lia)) as [_ [_ [Hin _]]].
        assert (Hm : (stages + stg1) mod stages = (k + 1 + 0) mod stages)
          by (rewrite slot_mod_b by lia; unfold stg1; f_equal; lia).
        destruct (Hin 0 ltac:(lia) Hm) as [_ Hr].
        unfold cp_slot_role in Hr.
        assert (Hltb : (stages + stg1 <? stages) = false) by (apply Nat.ltb_ge; lia).
        rewrite Hltb in Hr.
        destruct (Hr H1) as [R1 [R2 [R3 R4]]].
        repeat split; [exact R1 | exact R2
                      | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_vc2 | exact R3]
                      | eapply slot_readers_hb_mono; [exact Hvc_all_le_vc2 | exact R4]]. }

    (* Step 3: ldmatrix A on RoleT0, RoleT1 and ldmatrix B on RoleT0, RoleT1 *)
    destruct Hready_a as [Hra_o [Hra_p [Hra_w Hra_r]]].
    destruct Hready_b as [Hrb_o [Hrb_p [Hrb_w Hrb_r]]].
    assert (Hld_a : exists st3,
      run_actions st2 [ActGenericRead RoleT0 stg1; ActGenericRead RoleT1 stg1] = Some st3 /\
      rs_vc (es_roles st3 RoleT0) = vc_inc RoleT0 vc2 /\
      rs_vc (es_roles st3 RoleT1) = vc_inc RoleT1 vc2 /\
      rs_cp_pending (es_roles st3 RoleT0) = [] /\
      rs_cp_pending (es_roles st3 RoleT1) = [] /\
      rs_cp_queue (es_roles st3 RoleT0) = skipn 1 (rs_cp_queue (es_roles st RoleT0)) /\
      rs_cp_queue (es_roles st3 RoleT1) = skipn 1 (rs_cp_queue (es_roles st RoleT1)) /\
      es_slots st3 stg1 =
        mk_slot_record (sl_writer (es_slots st2 stg1))
          (epoch_pair_add RoleT1 (S (vc2 RoleT1))
             (epoch_pair_add RoleT0 (S (vc2 RoleT0)) (sl_readers (es_slots st2 stg1))))
          (sl_proxy (es_slots st2 stg1)) OwnerNone /\
      (forall s, s <> stg1 -> es_slots st3 s = es_slots st2 s)).
    { cbn [run_actions]. ew.
      rewrite Hra_p, Hra_o. cbn [slot_owner_allows_generic_read andb].
      fold vc2. rewrite Hra_w. ew.
      cbn [es_roles upd_slot set_unfenced]. rewrite upd_slot_same, upd_role_other by discriminate. cbn [es_roles set_unfenced].
      rewrite <- Hbar_vc_eq. fold vc2.
      cbn [sl_proxy sl_owner sl_readers].
      unfold slot_has_visible_writer in *. cbn [sl_writer].
      rewrite Hra_p, Hra_w. simpl.
      eexists; split; [reflexivity | split_and].
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); reflexivity.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); reflexivity.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hst2_p0.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hst2_p1.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hst2_q0.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hst2_q1.
      - rewrite upd_slot_same, !vc_inc_same. reflexivity.
      - intros s Hne. repeat (cbn [es_slots upd_role set_unfenced]; rewrite upd_slot_other by exact Hne). reflexivity. }
    destruct Hld_a as [st3 [Hst3_run [Hvc3_0 [Hvc3_1 [Hp3_0 [Hp3_1 [Hq3_0 [Hq3_1 [Hsl3_a Hsl3_o]]]]]]]]].
    pose proof (run_actions_preserves_meta _ _ _ Hst3_run) as [Hnr3 [Hns3 _]].

    assert (Hld_b : exists st4,
      run_actions st3 [ActGenericRead RoleT0 (stages + stg1); ActGenericRead RoleT1 (stages + stg1)] = Some st4 /\
      rs_vc (es_roles st4 RoleT0) = vc_inc RoleT0 (vc_inc RoleT0 vc2) /\
      rs_vc (es_roles st4 RoleT1) = vc_inc RoleT1 (vc_inc RoleT1 vc2) /\
      rs_cp_pending (es_roles st4 RoleT0) = [] /\
      rs_cp_pending (es_roles st4 RoleT1) = [] /\
      rs_cp_queue (es_roles st4 RoleT0) = skipn 1 (rs_cp_queue (es_roles st RoleT0)) /\
      rs_cp_queue (es_roles st4 RoleT1) = skipn 1 (rs_cp_queue (es_roles st RoleT1)) /\
      es_slots st4 (stages + stg1) =
        mk_slot_record (sl_writer (es_slots st2 (stages + stg1)))
          (epoch_pair_add RoleT1 (S (S (vc2 RoleT1)))
             (epoch_pair_add RoleT0 (S (S (vc2 RoleT0))) (sl_readers (es_slots st2 (stages + stg1)))))
          (sl_proxy (es_slots st2 (stages + stg1))) OwnerNone /\
      (forall s, s <> stages + stg1 -> es_slots st4 s = es_slots st3 s)).
    { cbn [run_actions]. ew.
      rewrite Hsl3_o by lia. rewrite Hrb_p, Hrb_o.
      cbn [slot_owner_allows_generic_read andb].
      rewrite Hvc3_0.
      assert (Hrb_w0 : slot_has_visible_writer (vc_inc RoleT0 vc2) (es_slots st2 (stages + stg1)) = true)
        by (eapply slot_has_visible_writer_mono; [apply vc_inc_le | exact Hrb_w]).
      rewrite Hrb_w0. ew.
      cbn [es_roles upd_slot set_unfenced]. rewrite upd_slot_same, upd_role_other by discriminate. cbn [es_roles set_unfenced].
      rewrite Hvc3_1.
      cbn [sl_proxy sl_owner sl_readers].
      assert (Hrb_w1 : slot_has_visible_writer (vc_inc RoleT1 vc2) (es_slots st2 (stages + stg1)) = true)
        by (eapply slot_has_visible_writer_mono; [apply vc_inc_le | exact Hrb_w]).
      unfold slot_has_visible_writer in *. cbn [sl_writer].
      rewrite Hrb_p, Hrb_w1. simpl.
      eexists; split; [reflexivity | split_and].
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); reflexivity.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); reflexivity.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hp3_0.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hp3_1.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hq3_0.
      - repeat (cbn [es_roles upd_slot set_unfenced]; (rewrite upd_role_same || rewrite upd_role_other by discriminate)); exact Hq3_1.
      - rewrite upd_slot_same, !vc_inc_same. reflexivity.
      - intros s Hne. repeat (cbn [es_slots upd_role set_unfenced]; rewrite upd_slot_other by exact Hne). reflexivity. }
    destruct Hld_b as [st4 [Hst4_run [Hvc4_0 [Hvc4_1 [Hp4_0 [Hp4_1 [Hq4_0 [Hq4_1 [Hsl4_b Hsl4_o]]]]]]]]].

    (* Deconstruct exec_stmt through the straight-line prefix up to AsyncBranchIf *)
    assert (Hmma_out : run_actions_outcome st
                         (lower_nvvm_op (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
                            (NvvmMmaSync "%acc_next" ["%a0"; "%a1"; "%a2"; "%a3"] ["%b0"; "%b1"]
                               ["%d0"; "%d1"; "%d2"; "%d3"] "m = 16, n = 8, k = 8" "tf32")) = ExecOk st)
      by reflexivity.
    assert (Hwait_out : run_actions_outcome st
                          (lower_nvvm_op (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
                             (NvvmCpAsyncWaitGroup (stages - 3))) = ExecOk st1).
    { apply run_actions_some_outcome. cbn [lower_nvvm_op map run_actions].
      rewrite Hw0, Hw1. reflexivity. }
    assert (Hlda_out : run_actions_outcome st2
                         (lower_nvvm_op (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
                            (NvvmLdMatrix "%frag_a" (mk_smem_slot_ref 0 1) 4 false)) = ExecOk st3).
    { apply run_actions_some_outcome. exact Hst3_run. }
    assert (Hldb_out : run_actions_outcome st3
                         (lower_nvvm_op (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
                            (NvvmLdMatrix "%frag_b" (mk_smem_slot_ref 1 1) 4 true)) = ExecOk st4).
    { apply run_actions_some_outcome.
      cbn [lower_nvvm_op map acc_slot_index cp_async_ring_cfg mk_ring_cfg
           ssr_buf ssr_stage mk_smem_slot_ref].
      rewrite Nat.mul_1_l. exact Hst4_run. }

    unfold cp_async_loop_body in Hexec. cbn [async_seq fold_right] in Hexec.
    let peel_step Hout :=
      match goal with
      | H : exec_stmt _ _ _ _ (AsyncSeq ?s1 _) ?st_c _ |- _ =>
          inversion H; subst; clear H;
          [ match goal with H1 : exec_stmt _ _ _ _ s1 st_c (ExecOk ?st_n) |- _ =>
              inversion H1; subst; rewrite Hout in *;
              match goal with Heq : ExecOk _ = ExecOk st_n |- _ =>
                inversion Heq; subst st_n; clear H1 Heq end end
          | match goal with H1 : exec_stmt _ _ _ _ s1 st_c ExecBlocked |- _ =>
              inversion H1; subst; congruence end
          | match goal with H1 : exec_stmt _ _ _ _ s1 st_c ExecErr |- _ =>
              inversion H1; subst; congruence end ]
      end in
    peel_step Hmma_out;
    peel_step Hwait_out;
    peel_step Hbar_out;
    peel_step Hlda_out;
    peel_step Hldb_out.

    (* Useful bounds for stg_last *)
    assert (Hstgl_ne_stg1 : stg_last <> stg1) by (unfold stg_last, stg1; apply mod_add_distinct; lia).
    assert (Hstgl_not_win : ~ cp_slot_in_window stages k stg_last).
    { intros [j [Hj Hm]]. rewrite slot_mod_a in Hm by lia.
      replace (k + 1 + j) with (k + (1 + j)) in Hm by lia.
      eapply (mod_add_distinct stages k (stages - 1) (1 + j)); try lia; exact Hm. }
    assert (Hstglb_not_win : ~ cp_slot_in_window stages k (stages + stg_last)).
    { intros [j [Hj Hm]]. rewrite slot_mod_b in Hm by lia.
      replace (k + 1 + j) with (k + (1 + j)) in Hm by lia.
      eapply (mod_add_distinct stages k (stages - 1) (1 + j)); try lia; exact Hm. }

    assert (Hvc2_le_40 : forall r', vc2 r' <= rs_vc (es_roles st4 RoleT0) r').
    { intros r'. rewrite Hvc4_0.
      transitivity (vc_inc RoleT0 vc2 r'); apply vc_inc_le. }
    assert (Hvc2_le_41 : forall r', vc2 r' <= rs_vc (es_roles st4 RoleT1) r').
    { intros r'. rewrite Hvc4_1.
      transitivity (vc_inc RoleT1 vc2 r'); apply vc_inc_le. }
    assert (Hvc4_join_le : forall r', vc2 r' <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) r').
    { intros r'. transitivity (rs_vc (es_roles st4 RoleT0) r'); [apply Hvc2_le_40 | apply vc_join_le_l]. }
    assert (Hvc_all_le_4j : forall r', vc_all r' <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) r').
    { intros r'. transitivity (vc2 r'); [apply Hvc_all_le_vc2 | apply Hvc4_join_le]. }

    assert (Hst4_meta : es_n_roles st4 = 2 /\ es_n_slots st4 = 2 * stages).
    { destruct (run_actions_preserves_meta _ _ _ Hst3_run) as [M1 [M2 _]].
      destruct (run_actions_preserves_meta _ _ _ Hst4_run) as [M3 [M4 _]]. lia. }
    destruct Hst4_meta as [Hnr4 Hns4].

    (* Queue helper for appending [entry] to skipn 1 *)
    assert (Hqueue_shift : forall r q_old entry,
      cp_queue_valid stages k r q_old ->
      let sid_last := if Nat.eqb r RoleT0 then stg_last else stages + stg_last in
      (entry = [sid_last] \/ entry = []) ->
      cp_queue_valid stages (S k) r (skipn 1 q_old ++ [entry])).
    { intros r q_old entry [Hlen Hq] sid_last Hent.
      split.
      - rewrite length_app, length_skipn. simpl. lia.
      - intros j Hj.
        destruct (Nat.lt_ge_cases j (stages - 3)) as [Hlt | Hge'].
        + rewrite app_nth1 by (rewrite length_skipn; lia).
          rewrite nth_skipn.
          replace (S k + 1 + j) with (k + 1 + (1 + j)) by lia.
          apply Hq. lia.
        + assert (Hjeq : j = stages - 3) by lia. subst j.
          rewrite app_nth2 by (rewrite length_skipn; lia).
          rewrite length_skipn, Hlen.
          replace (stages - 3 - (stages - 2 - 1)) with 0 by lia. simpl.
          replace (S (k + 1 + (stages - 3))) with (k + (stages - 1)) by lia.
          exact Hent. }

    (* 6. Prove both branches of AsyncBranchIf succeed via async_check and preserve inv *)
    assert (Hthen_ok : exists st7,
      async_check (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
        (cp_async_stage_issue (stages - 1)) st4 = Some [st7] /\
      cp_async_ring_inv stages (S k) st7).
    { assert (Hwr_a : slot_writable_by (rs_vc (es_roles st4 RoleT0)) (es_slots st4 stg_last) = true).
      { rewrite Hsl4_o by lia; rewrite Hsl3_o by exact Hstgl_ne_stg1;
        rewrite Hst2_sl, Hsl1b_o by lia; rewrite Hsl0a_o by exact Hstgl_ne_stg1;
        destruct (Hslots stg_last ltac:(lia)) as [Hw [Hr [_ Hnw]]];
        destruct (Hnw Hstgl_not_win) as [Hown _];
        unfold slot_writable_by; rewrite Hown; simpl;
        rewrite (slot_writer_hb_mono _ _ _ (fun r' => Nat.le_trans _ _ _ (Hvc_all_le_vc2 r') (Hvc2_le_40 r')) Hw);
        rewrite (slot_readers_hb_mono _ _ _ (fun r' => Nat.le_trans _ _ _ (Hvc_all_le_vc2 r') (Hvc2_le_40 r')) Hr);
        reflexivity. }
      assert (Hiss_a : exists st5,
        epoch_step st4 (ActCpAsyncIssue RoleT0 stg_last) = Some st5 /\
        es_n_roles st5 = 2 /\ es_n_slots st5 = 2 * stages /\
        rs_vc (es_roles st5 RoleT0) = rs_vc (es_roles st4 RoleT0) /\
        rs_cp_pending (es_roles st5 RoleT0) = [stg_last] /\
        rs_cp_queue (es_roles st5 RoleT0) = skipn 1 (rs_cp_queue (es_roles st RoleT0)) /\
        es_roles st5 RoleT1 = es_roles st4 RoleT1 /\
        es_slots st5 stg_last =
          mk_slot_record (sl_writer (es_slots st4 stg_last))
                         (sl_readers (es_slots st4 stg_last)) VisNone (OwnerCpAsync RoleT0) /\
        (forall s, s <> stg_last -> es_slots st5 s = es_slots st4 s)).
      { rewrite epoch_step_unfold_wf by wf_tac; unfold epoch_step_core; rewrite Hwr_a; eexists; split; [reflexivity | split_and]; try (simpl; lia).
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same. reflexivity.
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same. simpl. rewrite Hp4_0. reflexivity.
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same. exact Hq4_0.
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_other by discriminate. reflexivity.
        - rewrite upd_slot_same. reflexivity.
        - intros s Hne. rewrite upd_slot_other by exact Hne. reflexivity. }
      destruct Hiss_a as [st5 [Hst5_s [Hnr5 [Hns5 [Hvc5_0 [Hp5_0 [Hq5_0 [Hr5_1 [Hsl5_a Hsl5_o]]]]]]]]].
      assert (Hwr_b : slot_writable_by (rs_vc (es_roles st5 RoleT1)) (es_slots st5 (stages + stg_last)) = true).
      { rewrite Hr5_1, Hsl5_o by lia; rewrite Hsl4_o by lia;
        rewrite Hsl3_o by lia; rewrite Hst2_sl, Hsl1b_o by lia; rewrite Hsl0a_o by lia;
        destruct (Hslots (stages + stg_last) ltac:(lia)) as [Hw [Hr [_ Hnw]]];
        destruct (Hnw Hstglb_not_win) as [Hown _];
        unfold slot_writable_by; rewrite Hown; simpl;
        rewrite (slot_writer_hb_mono _ _ _ (fun r' => Nat.le_trans _ _ _ (Hvc_all_le_vc2 r') (Hvc2_le_41 r')) Hw);
        rewrite (slot_readers_hb_mono _ _ _ (fun r' => Nat.le_trans _ _ _ (Hvc_all_le_vc2 r') (Hvc2_le_41 r')) Hr);
        reflexivity. }
      assert (Hiss_b : exists st6,
        epoch_step st5 (ActCpAsyncIssue RoleT1 (stages + stg_last)) = Some st6 /\
        es_n_roles st6 = 2 /\ es_n_slots st6 = 2 * stages /\
        es_roles st6 RoleT0 = es_roles st5 RoleT0 /\
        rs_vc (es_roles st6 RoleT1) = rs_vc (es_roles st4 RoleT1) /\
        rs_cp_pending (es_roles st6 RoleT1) = [stages + stg_last] /\
        rs_cp_queue (es_roles st6 RoleT1) = skipn 1 (rs_cp_queue (es_roles st RoleT1)) /\
        es_slots st6 (stages + stg_last) =
          mk_slot_record (sl_writer (es_slots st5 (stages + stg_last)))
                         (sl_readers (es_slots st5 (stages + stg_last))) VisNone (OwnerCpAsync RoleT1) /\
        (forall s, s <> stages + stg_last -> es_slots st6 s = es_slots st5 s)).
      { rewrite epoch_step_unfold_wf by wf_tac; unfold epoch_step_core; rewrite Hwr_b; eexists; split; [reflexivity | split_and]; try (simpl; lia).
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_other by discriminate. reflexivity.
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same, Hr5_1. reflexivity.
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same, Hr5_1. simpl. rewrite Hp4_1. reflexivity.
        - cbn [es_roles upd_slot set_unfenced]. rewrite upd_role_same, Hr5_1. exact Hq4_1.
        - rewrite upd_slot_same. reflexivity.
        - intros s Hne. rewrite upd_slot_other by exact Hne. reflexivity. }
      destruct Hiss_b as [st6 [Hst6_s [Hnr6 [Hns6 [Hr6_0 [Hvc6_1 [Hp6_1 [Hq6_1 [Hsl6_b Hsl6_o]]]]]]]]].
      destruct (run_actions st6 [ActCpAsyncCommit RoleT0; ActCpAsyncCommit RoleT1]) as [st7|] eqn:Hcm;
        [| cbn [run_actions] in Hcm; ewH Hcm; discriminate].
      exists st7. split.
      - unfold cp_async_stage_issue. cbn [async_seq fold_right async_check lower_nvvm_op map
          complement_roles filter nat_in_list existsb orb negb Nat.eqb RoleT0 RoleT1
          acc_slot_index cp_async_ring_cfg mk_ring_cfg ssr_buf ssr_stage mk_smem_slot_ref run_actions].
        rewrite Nat.mul_0_l, Nat.add_0_l, Nat.mul_1_l.
        change (ActCpAsyncIssue 0) with (ActCpAsyncIssue RoleT0).
        change (ActCpAsyncIssue 1) with (ActCpAsyncIssue RoleT1).
        change (ActCpAsyncCommit 0) with (ActCpAsyncCommit RoleT0).
        change (ActCpAsyncCommit 1) with (ActCpAsyncCommit RoleT1).
        fold stg_last. rewrite Hst5_s. cbn [check_one check_all app].
        rewrite Hst6_s. cbn [check_one check_all app].
        change (match epoch_step st6 (ActCpAsyncCommit RoleT0) with
                | Some st' => match epoch_step st' (ActCpAsyncCommit RoleT1) with
                              | Some st'0 => Some st'0 | None => None end
                | None => None end)
          with (run_actions st6 [ActCpAsyncCommit RoleT0; ActCpAsyncCommit RoleT1]).
        rewrite Hcm. reflexivity.
      - cbn [run_actions] in Hcm. ewH Hcm. injection Hcm as Hst7.
        assert (Hnr7 : es_n_roles st7 = 2) by (rewrite <- Hst7; exact Hnr6).
        assert (Hns7 : es_n_slots st7 = 2 * stages) by (rewrite <- Hst7; exact Hns6).
        assert (Hsl7 : forall s, es_slots st7 s = es_slots st6 s) by (intros s; rewrite <- Hst7; reflexivity).
        assert (Hvc7_0 : rs_vc (es_roles st7 RoleT0) = rs_vc (es_roles st4 RoleT0)).
        { rewrite <- Hst7. rewrite upd_role_other by discriminate. rewrite upd_role_same, Hr6_0. exact Hvc5_0. }
        assert (Hvc7_1 : rs_vc (es_roles st7 RoleT1) = rs_vc (es_roles st4 RoleT1)).
        { rewrite <- Hst7. rewrite upd_role_same. simpl. exact Hvc6_1. }
        assert (Hp7_0 : rs_cp_pending (es_roles st7 RoleT0) = []).
        { rewrite <- Hst7. rewrite upd_role_other by discriminate. rewrite upd_role_same. reflexivity. }
        assert (Hp7_1 : rs_cp_pending (es_roles st7 RoleT1) = []).
        { rewrite <- Hst7. rewrite upd_role_same. reflexivity. }
        assert (Hq7_0 : rs_cp_queue (es_roles st7 RoleT0) = skipn 1 (rs_cp_queue (es_roles st RoleT0)) ++ [[stg_last]]).
        { rewrite <- Hst7. rewrite upd_role_other by discriminate. rewrite upd_role_same, Hr6_0. simpl. rewrite Hq5_0, Hp5_0. reflexivity. }
        assert (Hq7_1 : rs_cp_queue (es_roles st7 RoleT1) = skipn 1 (rs_cp_queue (es_roles st RoleT1)) ++ [[stages + stg_last]]).
        { rewrite <- Hst7. rewrite upd_role_same. simpl. rewrite Hq6_1, Hp6_1. reflexivity. }
        unfold cp_async_ring_inv. cbv zeta.
        split; [rewrite <- Hst7; cbn [es_role_threads upd_role set_unfenced]; wf_harvest; congruence|].
        split; [right; rewrite <- Hst7; cbn [es_bars upd_role set_unfenced]; clear Hst7; cp_bars_harvest; congruence|].
        split; [exact Hnr7 | split; [exact Hns7 | split; [exact Hp7_0 | split; [exact Hp7_1 | split; [| split]]]]].
        + rewrite Hq7_0. apply Hqueue_shift; [exact Hq0 | left; reflexivity].
        + rewrite Hq7_1. apply Hqueue_shift; [exact Hq1 | left; reflexivity].
        + intros s Hs. rewrite Hvc7_0, Hvc7_1, Hsl7.
          destruct (Nat.eq_dec s (stages + stg_last)) as [-> | Hne_bl].
          * rewrite Hsl6_b, Hsl5_o by lia. rewrite Hsl4_o by lia. rewrite Hsl3_o by lia.
            rewrite Hst2_sl, Hsl1b_o by lia. rewrite Hsl0a_o by lia.
            destruct (Hslots (stages + stg_last) ltac:(lia)) as [Hw [Hr _]].
            split_and.
            -- eapply slot_writer_hb_mono; [exact Hvc_all_le_4j | exact Hw].
            -- eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact Hr].
            -- intros j Hj Hm. unfold cp_slot_role.
               rewrite (proj2 (Nat.ltb_ge (stages + stg_last) stages) ltac:(lia)), Hq7_1. split.
               ++ intros _. reflexivity.
               ++ intros Hnil.
                  assert (Hjeq : j = stages - 3).
                  { rewrite slot_mod_b in Hm by lia.
                    destruct (Nat.eq_dec j (stages - 3)); [assumption|].
                    exfalso. replace (S k + 1 + j) with (k + (2 + j)) in Hm by lia.
                    eapply (mod_add_distinct stages k (stages - 1) (2 + j)); try lia; exact Hm. }
                  subst j. rewrite app_nth2 in Hnil by (rewrite length_skipn; destruct Hq1; lia).
                  rewrite length_skipn in Hnil. destruct Hq1 as [Hlen1 _].
                  rewrite Hlen1 in Hnil. replace (stages - 3 - (stages - 2 - 1)) with 0 in Hnil by lia.
                  discriminate.
            -- intros Hnw. exfalso. apply Hnw. exists (stages - 3). split; [lia|].
               rewrite slot_mod_b by lia. unfold stg_last. f_equal. lia.
          * rewrite Hsl6_o by exact Hne_bl.
            destruct (Nat.eq_dec s stg_last) as [-> | Hne_al].
            -- rewrite Hsl5_a, Hsl4_o by lia. rewrite Hsl3_o by exact Hstgl_ne_stg1.
               rewrite Hst2_sl, Hsl1b_o by lia. rewrite Hsl0a_o by exact Hstgl_ne_stg1.
               destruct (Hslots stg_last ltac:(lia)) as [Hw [Hr _]].
               split_and.
               ++ eapply slot_writer_hb_mono; [exact Hvc_all_le_4j | exact Hw].
               ++ eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact Hr].
               ++ intros j Hj Hm. unfold cp_slot_role.
                  rewrite (proj2 (Nat.ltb_lt stg_last stages) ltac:(lia)), Hq7_0. split.
                  ** intros _. reflexivity.
                  ** intros Hnil.
                     assert (Hjeq : j = stages - 3).
                     { rewrite slot_mod_a in Hm by lia.
                       destruct (Nat.eq_dec j (stages - 3)); [assumption|].
                       exfalso. replace (S k + 1 + j) with (k + (2 + j)) in Hm by lia.
                       eapply (mod_add_distinct stages k (stages - 1) (2 + j)); try lia; exact Hm. }
                     subst j. rewrite app_nth2 in Hnil by (rewrite length_skipn; destruct Hq0; lia).
                     rewrite length_skipn in Hnil. destruct Hq0 as [Hlen0 _].
                     rewrite Hlen0 in Hnil. replace (stages - 3 - (stages - 2 - 1)) with 0 in Hnil by lia.
                     discriminate.
               ++ intros Hnw. exfalso. apply Hnw. exists (stages - 3). split; [lia|].
                  rewrite slot_mod_a by lia. unfold stg_last. f_equal. lia.
            -- rewrite Hsl5_o by exact Hne_al.
               destruct (Nat.eq_dec s (stages + stg1)) as [-> | Hne_b1].
               ++ rewrite Hsl4_b.
                  assert (Hvc4j_0 : S (S (vc2 RoleT0)) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT0)
                    by (unfold vc_join; rewrite Hvc4_0, !vc_inc_same; lia).
                  assert (Hvc4j_1 : S (S (vc2 RoleT1)) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT1)
                    by (unfold vc_join; rewrite Hvc4_1, !vc_inc_same; lia).
                  assert (Hrb_r4 : slot_readers_happen_before
                                     (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                     (mk_slot_record (sl_writer (es_slots st2 (stages + stg1)))
                                        (epoch_pair_add RoleT1 (S (S (vc2 RoleT1)))
                                           (epoch_pair_add RoleT0 (S (S (vc2 RoleT0))) (sl_readers (es_slots st2 (stages + stg1)))))
                                        (sl_proxy (es_slots st2 (stages + stg1))) OwnerNone) = true).
                  { unfold slot_readers_happen_before. simpl.
                    apply epoch_pair_add_hb; [exact Hvc4j_1|].
                    apply epoch_pair_add_hb; [exact Hvc4j_0|].
                    eapply slot_readers_hb_mono; [exact Hvc4_join_le | exact Hrb_r]. }
                  assert (Hrb_w4 : slot_has_visible_writer
                                     (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                     (es_slots st2 (stages + stg1)) = true)
                    by (eapply slot_has_visible_writer_mono; [exact Hvc4_join_le | exact Hrb_w]).
                  assert (Hrb_whb : slot_writer_happens_before
                                      (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                      (es_slots st2 (stages + stg1)) = true).
                  { unfold slot_writer_happens_before, slot_has_visible_writer in *.
                    destruct (sl_writer (es_slots st2 (stages + stg1))); [exact Hrb_w4 | discriminate]. }
                  split_and; try assumption; try reflexivity.
                  ** intros j Hj Hm. exfalso.
                     rewrite slot_mod_b in Hm by lia.
                     replace (S k + 1 + j) with (k + (2 + j)) in Hm by lia.
                     eapply (mod_add_distinct stages k 1 (2 + j)); try lia; exact Hm.
                  ** intros _. repeat split; assumption.
               ++ rewrite Hsl4_o by exact Hne_b1.
                  destruct (Nat.eq_dec s stg1) as [-> | Hne_a1].
                  ** rewrite Hsl3_a.
                     assert (Hvc4j_0 : S (vc2 RoleT0) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT0)
                       by (unfold vc_join; rewrite Hvc4_0, !vc_inc_same; lia).
                     assert (Hvc4j_1 : S (vc2 RoleT1) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT1)
                       by (unfold vc_join; rewrite Hvc4_1, !vc_inc_same; lia).
                     assert (Hra_r4 : slot_readers_happen_before
                                        (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                        (mk_slot_record (sl_writer (es_slots st2 stg1))
                                           (epoch_pair_add RoleT1 (S (vc2 RoleT1))
                                              (epoch_pair_add RoleT0 (S (vc2 RoleT0)) (sl_readers (es_slots st2 stg1))))
                                           (sl_proxy (es_slots st2 stg1)) OwnerNone) = true).
                     { unfold slot_readers_happen_before. simpl.
                       apply epoch_pair_add_hb; [exact Hvc4j_1|].
                       apply epoch_pair_add_hb; [exact Hvc4j_0|].
                       eapply slot_readers_hb_mono; [exact Hvc4_join_le | exact Hra_r]. }
                     assert (Hra_w4 : slot_has_visible_writer
                                        (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                        (es_slots st2 stg1) = true)
                       by (eapply slot_has_visible_writer_mono; [exact Hvc4_join_le | exact Hra_w]).
                     assert (Hra_whb : slot_writer_happens_before
                                         (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                         (es_slots st2 stg1) = true).
                     { unfold slot_writer_happens_before, slot_has_visible_writer in *.
                       destruct (sl_writer (es_slots st2 stg1)); [exact Hra_w4 | discriminate]. }
                     split_and; try assumption; try reflexivity.
                     --- intros j Hj Hm. exfalso.
                         rewrite slot_mod_a in Hm by lia.
                         replace (S k + 1 + j) with (k + (2 + j)) in Hm by lia.
                         eapply (mod_add_distinct stages k 1 (2 + j)); try lia; exact Hm.
                     --- intros _. repeat split; assumption.
                  ** rewrite Hsl3_o by exact Hne_a1.
                     rewrite Hst2_sl, Hsl1b_o by exact Hne_b1.
                     rewrite Hsl0a_o by exact Hne_a1.
                     destruct (Hslots s Hs) as [Hw [Hr [Hin Hnw]]].
                     assert (Hs_ne_last : s mod stages <> (k + (stages - 1)) mod stages).
                     { intro Hm.
                       destruct (Nat.lt_ge_cases s stages) as [Hlt | Hge'].
                       - rewrite slot_mod_a in Hm by lia. apply Hne_al. exact Hm.
                       - assert (Hs_eq : s = stages + (s - stages)) by lia.
                         rewrite Hs_eq, slot_mod_b in Hm by lia.
                         apply Hne_bl. unfold stg_last. lia. }
                     assert (Hs_ne_1 : s mod stages <> (k + 1) mod stages).
                     { intro Hm.
                       destruct (Nat.lt_ge_cases s stages) as [Hlt | Hge'].
                       - rewrite slot_mod_a in Hm by lia. apply Hne_a1. exact Hm.
                       - assert (Hs_eq : s = stages + (s - stages)) by lia.
                         rewrite Hs_eq, slot_mod_b in Hm by lia.
                         apply Hne_b1. unfold stg1. lia. }
                     split_and.
                     --- eapply slot_writer_hb_mono; [exact Hvc_all_le_4j | exact Hw].
                     --- eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact Hr].
                     --- intros j Hj Hm.
                         assert (Hjlt : j < stages - 3).
                         { destruct (Nat.eq_dec j (stages - 3)); [|lia].
                           subst j. exfalso. apply Hs_ne_last.
                           replace (k + (stages - 1)) with (S k + 1 + (stages - 3)) by lia. exact Hm. }
                         assert (Hm' : s mod stages = (k + 1 + S j) mod stages)
                           by (replace (k + 1 + S j) with (S k + 1 + j) by lia; exact Hm).
                         destruct (Hin (S j) ltac:(lia) Hm') as [Hown Hrd].
                         unfold cp_slot_role in *.
                         destruct (s <? stages);
                           [rewrite Hq7_0; rewrite app_nth1 by (rewrite length_skipn; destruct Hq0; lia); rewrite nth_skipn
                           |rewrite Hq7_1; rewrite app_nth1 by (rewrite length_skipn; destruct Hq1; lia); rewrite nth_skipn];
                           (split; [exact Hown | intros Hnil; destruct (Hrd Hnil) as [R1 [R2 [R3 R4]]];
                                    unfold cp_slot_ready; split_and; [exact R1 | exact R2
                                               | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_4j | exact R3]
                                               | eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact R4]]]).
                     --- intros Hnw'.
                         assert (Hnw_old : ~ cp_slot_in_window stages k s).
                         { intros [j [Hj Hm]]. destruct j as [|j'].
                           - apply Hs_ne_1. replace (k + 1) with (k + 1 + 0) by lia. exact Hm.
                           - apply Hnw'. exists j'. split; [lia|].
                             replace (S k + 1 + j') with (k + 1 + S j') by lia. exact Hm. }
                         destruct (Hnw Hnw_old) as [R1 [R2 [R3 R4]]].
                         repeat split; [exact R1 | exact R2
                                       | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_4j | exact R3]
                                       | eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact R4]]. }

    assert (Helse_ok : exists st7,
      async_check (cp_async_ring_cfg stages) [RoleT0; RoleT1] false k
        (AsyncNvvm NvvmCpAsyncCommitGroup) st4 = Some [st7] /\
      cp_async_ring_inv stages (S k) st7).
    { destruct (run_actions st4 [ActCpAsyncCommit RoleT0; ActCpAsyncCommit RoleT1]) as [st7|] eqn:Hcm;
        [| cbn [run_actions] in Hcm; ewH Hcm; discriminate].
      exists st7. split; [cbn [async_check lower_nvvm_op map check_one]; rewrite Hcm; reflexivity|].
      cbn [run_actions] in Hcm. ewH Hcm. injection Hcm as Hst7.
      assert (Hnr7 : es_n_roles st7 = 2) by (rewrite <- Hst7; exact Hnr4).
      assert (Hns7 : es_n_slots st7 = 2 * stages) by (rewrite <- Hst7; exact Hns4).
      assert (Hsl7 : forall s, es_slots st7 s = es_slots st4 s) by (intros s; rewrite <- Hst7; reflexivity).
      assert (Hvc7_0 : rs_vc (es_roles st7 RoleT0) = rs_vc (es_roles st4 RoleT0))
        by (rewrite <- Hst7; rewrite upd_role_other by discriminate; rewrite upd_role_same; reflexivity).
      assert (Hvc7_1 : rs_vc (es_roles st7 RoleT1) = rs_vc (es_roles st4 RoleT1))
        by (rewrite <- Hst7; rewrite upd_role_same; simpl; reflexivity).
      assert (Hp7_0 : rs_cp_pending (es_roles st7 RoleT0) = [])
        by (rewrite <- Hst7; rewrite upd_role_other by discriminate; rewrite upd_role_same; reflexivity).
      assert (Hp7_1 : rs_cp_pending (es_roles st7 RoleT1) = [])
        by (rewrite <- Hst7; rewrite upd_role_same; reflexivity).
      assert (Hq7_0 : rs_cp_queue (es_roles st7 RoleT0) = skipn 1 (rs_cp_queue (es_roles st RoleT0)) ++ [[]]).
      { rewrite <- Hst7. rewrite upd_role_other by discriminate. rewrite upd_role_same. simpl. rewrite Hq4_0, Hp4_0. reflexivity. }
      assert (Hq7_1 : rs_cp_queue (es_roles st7 RoleT1) = skipn 1 (rs_cp_queue (es_roles st RoleT1)) ++ [[]]).
      { rewrite <- Hst7. rewrite upd_role_same. simpl. rewrite Hq4_1, Hp4_1. reflexivity. }
      unfold cp_async_ring_inv. cbv zeta.
      split; [rewrite <- Hst7; cbn [es_role_threads upd_role set_unfenced]; wf_harvest; congruence|].
      split; [right; rewrite <- Hst7; cbn [es_bars upd_role set_unfenced]; clear Hst7; cp_bars_harvest; congruence|].
      split; [exact Hnr7 | split; [exact Hns7 | split; [exact Hp7_0 | split; [exact Hp7_1 | split; [| split]]]]].
      + rewrite Hq7_0. apply Hqueue_shift; [exact Hq0 | right; reflexivity].
      + rewrite Hq7_1. apply Hqueue_shift; [exact Hq1 | right; reflexivity].
      + intros s Hs. rewrite Hvc7_0, Hvc7_1, Hsl7.
        destruct (Nat.eq_dec s (stages + stg1)) as [-> | Hne_b1].
        * rewrite Hsl4_b.
          assert (Hvc4j_0 : S (S (vc2 RoleT0)) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT0)
            by (unfold vc_join; rewrite Hvc4_0, !vc_inc_same; lia).
          assert (Hvc4j_1 : S (S (vc2 RoleT1)) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT1)
            by (unfold vc_join; rewrite Hvc4_1, !vc_inc_same; lia).
          assert (Hrb_r4 : slot_readers_happen_before
                             (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                             (mk_slot_record (sl_writer (es_slots st2 (stages + stg1)))
                                (epoch_pair_add RoleT1 (S (S (vc2 RoleT1)))
                                   (epoch_pair_add RoleT0 (S (S (vc2 RoleT0))) (sl_readers (es_slots st2 (stages + stg1)))))
                                (sl_proxy (es_slots st2 (stages + stg1))) OwnerNone) = true).
          { unfold slot_readers_happen_before. simpl.
            apply epoch_pair_add_hb; [exact Hvc4j_1|].
            apply epoch_pair_add_hb; [exact Hvc4j_0|].
            eapply slot_readers_hb_mono; [exact Hvc4_join_le | exact Hrb_r]. }
          assert (Hrb_w4 : slot_has_visible_writer
                             (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                             (es_slots st2 (stages + stg1)) = true)
            by (eapply slot_has_visible_writer_mono; [exact Hvc4_join_le | exact Hrb_w]).
          assert (Hrb_whb : slot_writer_happens_before
                              (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                              (es_slots st2 (stages + stg1)) = true).
          { unfold slot_writer_happens_before, slot_has_visible_writer in *.
            destruct (sl_writer (es_slots st2 (stages + stg1))); [exact Hrb_w4 | discriminate]. }
          split_and; try assumption; try reflexivity.
          -- intros j Hj Hm. exfalso.
             rewrite slot_mod_b in Hm by lia.
             replace (S k + 1 + j) with (k + (2 + j)) in Hm by lia.
             eapply (mod_add_distinct stages k 1 (2 + j)); try lia; exact Hm.
          -- intros _. repeat split; assumption.
        * rewrite Hsl4_o by exact Hne_b1.
          destruct (Nat.eq_dec s stg1) as [-> | Hne_a1].
          -- rewrite Hsl3_a.
             assert (Hvc4j_0 : S (vc2 RoleT0) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT0)
               by (unfold vc_join; rewrite Hvc4_0, !vc_inc_same; lia).
             assert (Hvc4j_1 : S (vc2 RoleT1) <= vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)) RoleT1)
               by (unfold vc_join; rewrite Hvc4_1, !vc_inc_same; lia).
             assert (Hra_r4 : slot_readers_happen_before
                                (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                (mk_slot_record (sl_writer (es_slots st2 stg1))
                                   (epoch_pair_add RoleT1 (S (vc2 RoleT1))
                                      (epoch_pair_add RoleT0 (S (vc2 RoleT0)) (sl_readers (es_slots st2 stg1))))
                                   (sl_proxy (es_slots st2 stg1)) OwnerNone) = true).
             { unfold slot_readers_happen_before. simpl.
               apply epoch_pair_add_hb; [exact Hvc4j_1|].
               apply epoch_pair_add_hb; [exact Hvc4j_0|].
               eapply slot_readers_hb_mono; [exact Hvc4_join_le | exact Hra_r]. }
             assert (Hra_w4 : slot_has_visible_writer
                                (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                (es_slots st2 stg1) = true)
               by (eapply slot_has_visible_writer_mono; [exact Hvc4_join_le | exact Hra_w]).
             assert (Hra_whb : slot_writer_happens_before
                                 (vc_join (rs_vc (es_roles st4 RoleT0)) (rs_vc (es_roles st4 RoleT1)))
                                 (es_slots st2 stg1) = true).
             { unfold slot_writer_happens_before, slot_has_visible_writer in *.
               destruct (sl_writer (es_slots st2 stg1)); [exact Hra_w4 | discriminate]. }
             split_and; try assumption; try reflexivity.
             ++ intros j Hj Hm. exfalso.
                rewrite slot_mod_a in Hm by lia.
                replace (S k + 1 + j) with (k + (2 + j)) in Hm by lia.
                eapply (mod_add_distinct stages k 1 (2 + j)); try lia; exact Hm.
             ++ intros _. repeat split; assumption.
          -- rewrite Hsl3_o by exact Hne_a1.
             rewrite Hst2_sl, Hsl1b_o by exact Hne_b1.
             rewrite Hsl0a_o by exact Hne_a1.
             destruct (Hslots s Hs) as [Hw [Hr [Hin Hnw]]].
             assert (Hs_ne_1 : s mod stages <> (k + 1) mod stages).
             { intro Hm.
               destruct (Nat.lt_ge_cases s stages) as [Hlt | Hge'].
               - rewrite slot_mod_a in Hm by lia. apply Hne_a1. exact Hm.
               - assert (Hs_eq : s = stages + (s - stages)) by lia.
                 rewrite Hs_eq, slot_mod_b in Hm by lia.
                 apply Hne_b1. unfold stg1. lia. }
             split_and.
             ++ eapply slot_writer_hb_mono; [exact Hvc_all_le_4j | exact Hw].
             ++ eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact Hr].
             ++ intros j Hj Hm.
                destruct (Nat.eq_dec j (stages - 3)) as [-> | Hne_j].
                ** assert (Hnw_old : ~ cp_slot_in_window stages k s).
                   { intros [j0 [Hj0 Hm0]]. rewrite Hm in Hm0.
                     replace (S k + 1 + (stages - 3)) with (k + (stages - 1)) in Hm0 by lia.
                     replace (k + 1 + j0) with (k + (1 + j0)) in Hm0 by lia.
                     eapply (mod_add_distinct stages k (stages - 1) (1 + j0)); try lia; exact Hm0. }
                   destruct (Hnw Hnw_old) as [R1 [R2 [R3 R4]]].
                   unfold cp_slot_role.
                   destruct (s <? stages);
                     [rewrite Hq7_0; rewrite app_nth2 by (rewrite length_skipn; destruct Hq0; lia); rewrite length_skipn;
                      destruct Hq0 as [Hlen0 _]; rewrite Hlen0; replace (stages - 3 - (stages - 2 - 1)) with 0 by lia
                     |rewrite Hq7_1; rewrite app_nth2 by (rewrite length_skipn; destruct Hq1; lia); rewrite length_skipn;
                      destruct Hq1 as [Hlen1 _]; rewrite Hlen1; replace (stages - 3 - (stages - 2 - 1)) with 0 by lia];
                     (simpl; split; [discriminate | intros _; unfold cp_slot_ready; split_and;
                       [exact R1 | exact R2
                       | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_4j | exact R3]
                       | eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact R4]]]).
                ** assert (Hm' : s mod stages = (k + 1 + S j) mod stages)
                     by (replace (k + 1 + S j) with (S k + 1 + j) by lia; exact Hm).
                   destruct (Hin (S j) ltac:(lia) Hm') as [Hown Hrd].
                   unfold cp_slot_role in *.
                   destruct (s <? stages);
                     [rewrite Hq7_0; rewrite app_nth1 by (rewrite length_skipn; destruct Hq0; lia); rewrite nth_skipn
                     |rewrite Hq7_1; rewrite app_nth1 by (rewrite length_skipn; destruct Hq1; lia); rewrite nth_skipn];
                     (split; [exact Hown | intros Hnil; destruct (Hrd Hnil) as [R1 [R2 [R3 R4]]];
                              unfold cp_slot_ready; split_and; [exact R1 | exact R2
                                         | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_4j | exact R3]
                                         | eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact R4]]]).
             ++ intros Hnw'.
                assert (Hnw_old : ~ cp_slot_in_window stages k s).
                { intros [j [Hj Hm]]. destruct j as [|j'].
                  - apply Hs_ne_1. replace (k + 1) with (k + 1 + 0) by lia. exact Hm.
                  - apply Hnw'. exists j'. split; [lia|].
                    replace (S k + 1 + j') with (k + 1 + S j') by lia. exact Hm. }
                destruct (Hnw Hnw_old) as [R1 [R2 [R3 R4]]].
                repeat split; [exact R1 | exact R2
                              | eapply slot_has_visible_writer_mono; [exact Hvc_all_le_4j | exact R3]
                              | eapply slot_readers_hb_mono; [exact Hvc_all_le_4j | exact R4]]. }

    (* 7. Combine with AsyncSeq (AsyncBranchIf ...) AsyncSkip *)
    destruct Hthen_ok as [st_t [Hchk_t Hinv_t]].
    destruct Helse_ok as [st_e [Hchk_e Hinv_e]].
    match goal with H : exec_stmt _ _ _ _ (AsyncSeq (AsyncBranchIf _ _ _) AsyncSkip) st4 _ |- _ =>
      inversion H; subst; clear H end.
    - match goal with Hsk : exec_stmt _ _ _ _ AsyncSkip _ _ |- _ =>
        inversion Hsk; subst; clear Hsk end.
      match goal with Hbr : exec_stmt _ _ _ _ (AsyncBranchIf _ _ _) st4 _ |- _ =>
        inversion Hbr; subst; clear Hbr end.
      + eapply async_check_single in Hchk_t; [| eassumption].
        inversion Hchk_t; subst. split; [discriminate | intros st' E; inversion E; subst; exact Hinv_t].
      + eapply async_check_single in Hchk_e; [| eassumption].
        inversion Hchk_e; subst. split; [discriminate | intros st' E; inversion E; subst; exact Hinv_e].
    - split; [discriminate | intros; discriminate].
    - exfalso.
      match goal with Hbr : exec_stmt _ _ _ _ (AsyncBranchIf _ _ _) _ ExecErr |- _ =>
        inversion Hbr; subst; clear Hbr end.
      + eapply async_check_single in Hchk_t; [| eassumption].
        discriminate.
      + eapply async_check_single in Hchk_e; [| eassumption].
        discriminate.
  Qed.

  (** Universal [CpAsyncRing] loop soundness: for EVERY [stages >= 3], EVERY
      trip count [n >= 0] (including [0]), and EVERY execution outcome [o]
      (covering BOTH branches of [AsyncBranchIf %wfull]), [o <> ExecErr]! *)
  Theorem cp_async_ring_no_err :
    forall stages st0,
      stages >= 3 ->
      cp_async_ring_inv stages 0 st0 ->
      forall n o,
        exec_for (cp_async_ring_cfg stages) [RoleT0; RoleT1] false 0 n
          (cp_async_loop_body stages) st0 o ->
        o <> ExecErr /\ (forall st', o = ExecOk st' -> cp_async_ring_inv stages n st').
  Proof.
    intros stages st0 Hge Hinv0 n o Hfor.
    eapply async_check_loop_no_err with (Inv := cp_async_ring_inv stages) (it0 := 0); [|exact Hfor].
    split; [exact Hinv0|].
    intros iv st o' Hinv Hexec. simpl in *.
    eapply cp_async_loop_body_preserves_inv; eauto.
  Qed.

  (** Epilogue drain never errors from any [cp_async_ring_inv stages n st]. *)
  Theorem cp_async_drain_no_err :
    forall stages n st o,
      cp_async_ring_inv stages n st ->
      exec_stmt (cp_async_ring_cfg stages) [RoleT0; RoleT1] false n
        cp_async_drain st o ->
      o <> ExecErr.
  Proof.
    intros stages n st o [Hth [Hb0 [Hnroles _]]] Hexec.
    destruct (epoch_step st (ActCpAsyncWait RoleT0 0)) as [st1a|] eqn:Ew0;
      [| rewrite epoch_step_unfold_wf in Ew0 by wf_tac; simpl in Ew0; discriminate].
    destruct (epoch_step_preserves_meta _ _ _ Ew0) as [M0 _].
    destruct (epoch_step st1a (ActCpAsyncWait RoleT1 0)) as [st1|] eqn:Ew1;
      [| rewrite epoch_step_unfold_wf in Ew1 by wf_tac; simpl in Ew1; discriminate].
    destruct (epoch_step_preserves_meta _ _ _ Ew1) as [M1 _].
    assert (Hth1 : es_role_threads st1 = cp_async_threads).
    { destruct (epoch_step_preserves_meta _ _ _ Ew0) as [_ [_ T0]].
      destruct (epoch_step_preserves_meta _ _ _ Ew1) as [_ [_ T1]]. congruence. }
    assert (Hb1 : cp_bar0 st1)
      by (eapply cp_bar0_step; [exact Ew1 | reflexivity |];
          eapply cp_bar0_step; [exact Ew0 | reflexivity | exact Hb0]).
    destruct (cp_bar_step_some st1 ltac:(lia) Hth1 Hb1) as [st2 [Eb _]].
    assert (Hchk : async_check (cp_async_ring_cfg stages) [RoleT0; RoleT1] false n
                     cp_async_drain st = Some [st2]).
    { unfold cp_async_drain. cbn [async_seq fold_right async_check lower_nvvm_op map run_actions].
      rewrite Ew0, Ew1. cbn [check_one check_all app].
      unfold exec_barrier_opt. rewrite M1, M0, Hnroles.
      cbn [nat_list_eqb seq RoleT0 RoleT1 Nat.eqb andb N.to_nat].
      rewrite Eb. reflexivity. }
    eapply async_check_no_err; [exact Hchk | exact Hexec].
  Qed.

  (** Single-call boolean reflection checker for [cp_async_ring_inv 3 0 st]. *)
  Definition check_cp_slot_ready (vc : vclock) (sl : slot_record) : bool :=
    slot_owner_is_none (sl_owner sl) &&
    proxy_generic_ok (sl_proxy sl) &&
    slot_has_visible_writer vc sl &&
    slot_readers_happen_before vc sl.

  Lemma check_cp_slot_ready_ok : forall vc sl,
    check_cp_slot_ready vc sl = true -> cp_slot_ready vc sl.
  Proof.
    intros vc sl H. unfold check_cp_slot_ready in H.
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
    unfold cp_slot_ready. repeat split; try assumption.
    destruct (sl_owner sl); try discriminate; reflexivity.
  Qed.

  Definition check_cp_ring_inv_3 (st : epoch_state) : bool :=
    let vc_all := vc_join (rs_vc (es_roles st RoleT0)) (rs_vc (es_roles st RoleT1)) in
    (es_n_roles st =? 2) &&
    (es_n_slots st =? 6) &&
    (match es_bars st 0 with
     | None => true
     | Some (ps, c) => nat_list_eqb ps [0; 1] && (c =? 128)
     end) &&
    (match rs_cp_pending (es_roles st RoleT0) with [] => true | _ => false end) &&
    (match rs_cp_pending (es_roles st RoleT1) with [] => true | _ => false end) &&
    (match rs_cp_queue (es_roles st RoleT0) with [q0] => nat_list_eqb q0 [1] | _ => false end) &&
    (match rs_cp_queue (es_roles st RoleT1) with [q1] => nat_list_eqb q1 [4] | _ => false end) &&
    forallb (fun s =>
      slot_writer_happens_before vc_all (es_slots st s) &&
      slot_readers_happen_before vc_all (es_slots st s)) [0; 1; 2; 3; 4; 5] &&
    (match sl_owner (es_slots st 1) with OwnerCpAsync 0 => true | _ => false end) &&
    (match sl_owner (es_slots st 4) with OwnerCpAsync 1 => true | _ => false end) &&
    check_cp_slot_ready vc_all (es_slots st 0) &&
    check_cp_slot_ready vc_all (es_slots st 2) &&
    check_cp_slot_ready vc_all (es_slots st 3) &&
    check_cp_slot_ready vc_all (es_slots st 5).

  Lemma check_cp_ring_inv_3_ok : forall st,
    es_role_threads st = cp_async_threads ->
    check_cp_ring_inv_3 st = true -> cp_async_ring_inv 3 0 st.
  Proof.
    intros st Hth H.
    assert (Hb0 : cp_bar0 st).
    { unfold check_cp_ring_inv_3 in H.
      repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
      unfold cp_bar0.
      match goal with Hb : match es_bars st 0 with None => _ | Some _ => _ end = true |- _ =>
        destruct (es_bars st 0) as [[ps c]|]; [right|left; reflexivity];
        apply andb_prop in Hb as [Hps Hc]; apply nat_list_eqb_eq in Hps;
        apply Nat.eqb_eq in Hc; subst; reflexivity end. } unfold check_cp_ring_inv_3 in H.
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
    repeat match goal with H : (_ =? _)%nat = true |- _ => apply Nat.eqb_eq in H end.
    destruct (rs_cp_pending (es_roles st RoleT0)) eqn:Hp0; [|discriminate].
    destruct (rs_cp_pending (es_roles st RoleT1)) eqn:Hp1; [|discriminate].
    destruct (rs_cp_queue (es_roles st RoleT0)) as [|q0h [|]] eqn:Hq0; try discriminate.
    match goal with Hq : nat_list_eqb q0h [1] = true |- _ => apply nat_list_eqb_eq in Hq; subst q0h end.
    destruct (rs_cp_queue (es_roles st RoleT1)) as [|q1h [|]] eqn:Hq1; try discriminate.
    match goal with Hq : nat_list_eqb q1h [4] = true |- _ => apply nat_list_eqb_eq in Hq; subst q1h end.
    destruct (sl_owner (es_slots st 1)) as [|[|]| | | |] eqn:Ho1; try discriminate.
    destruct (sl_owner (es_slots st 4)) as [|[|[|]]| | | |] eqn:Ho4; try discriminate.
    unfold cp_async_ring_inv. cbv zeta.
    split; [exact Hth | split; [exact Hb0 |]].
    split; [lia | split; [lia | split; [exact Hp0 | split; [exact Hp1 | split; [| split]]]]].
    - rewrite Hq0. split; [reflexivity | intros j Hj; destruct j; try lia; left; reflexivity].
    - rewrite Hq1. split; [reflexivity | intros j Hj; destruct j; try lia; left; reflexivity].
    - intros s Hs.
      assert (Hwb : slot_writer_happens_before
                      (vc_join (rs_vc (es_roles st RoleT0)) (rs_vc (es_roles st RoleT1)))
                      (es_slots st s) = true /\
                    slot_readers_happen_before
                      (vc_join (rs_vc (es_roles st RoleT0)) (rs_vc (es_roles st RoleT1)))
                      (es_slots st s) = true).
      { match goal with Hfb : forallb _ [0; 1; 2; 3; 4; 5] = true |- _ =>
          rewrite forallb_forall in Hfb;
          assert (Hin : In s [0; 1; 2; 3; 4; 5]) by (destruct s as [|[|[|[|[|[|s']]]]]]; simpl; lia || auto 10);
          specialize (Hfb s Hin); apply andb_prop in Hfb; exact Hfb end. }
      destruct Hwb as [Hw Hr]. split_and; [exact Hw | exact Hr | |].
      + intros j Hj Hm. destruct j; [|lia].
        destruct s as [|[|[|[|[|[|s']]]]]]; try lia; simpl in Hm; try discriminate.
        * unfold cp_slot_role. simpl. rewrite Hq0. split; [intros _; exact Ho1 | discriminate].
        * unfold cp_slot_role. simpl. rewrite Hq1. split; [intros _; exact Ho4 | discriminate].
      + intros Hnw.
        destruct s as [|[|[|[|[|[|s']]]]]]; try lia;
          try (apply check_cp_slot_ready_ok; assumption);
          (exfalso; apply Hnw; exists 0; split; [lia | reflexivity]).
  Qed.

  (** Concrete prologue invariant lemma for [STAGES = 3]. *)
  Lemma cp_async_prologue_3_inv :
    exists st0,
      async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
        (cp_async_prologue 3) (cp_async_init_state 3) = Some [st0] /\
      cp_async_ring_inv 3 0 st0.
  Proof.
    assert (Hok :
      match async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
              (cp_async_prologue 3) (cp_async_init_state 3) with
      | Some [st0] => check_cp_ring_inv_3 st0
      | _ => false
      end = true) by (vm_compute; reflexivity).
    assert (Hth :
      match async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
              (cp_async_prologue 3) (cp_async_init_state 3) with
      | Some [st0] => es_role_threads st0 = cp_async_threads
      | _ => False
      end) by (vm_compute; reflexivity).
    destruct (async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                (cp_async_prologue 3) (cp_async_init_state 3)) as [[|st0 [|? ?]]|] eqn:Echk;
      [discriminate Hok | | discriminate Hok | discriminate Hok].
    exists st0. split; [reflexivity|].
    apply check_cp_ring_inv_3_ok; [exact Hth | exact Hok].
  Qed.

  (** Adversarial counterexample: deleting [AsyncBarrier 0] from the
      [CpAsyncRing] loop body causes [ExecErr] (and [async_check = None])
      because [RoleT1] reads A (copied by [RoleT0]) without a barrier! *)
  Theorem cex_cp_async_ring_missing_barrier :
    exists st0,
      async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
        (cp_async_prologue 3) (cp_async_init_state 3) = Some [st0] /\
      async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
        (cp_async_loop_body_no_barrier 3) st0 = None /\
      exec_stmt (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
        (cp_async_loop_body_no_barrier 3) st0 ExecErr.
  Proof.
    assert (Hchk_none :
      match async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
              (cp_async_prologue 3) (cp_async_init_state 3) with
      | Some [st0] =>
          match async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                  (cp_async_loop_body_no_barrier 3) st0 with
          | None => true
          | Some _ => false
          end
      | _ => false
      end = true) by (vm_compute; reflexivity).
    destruct (async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                (cp_async_prologue 3) (cp_async_init_state 3)) as [[|st0 [|? ?]]|] eqn:Echk;
      [discriminate Hchk_none | | discriminate Hchk_none | discriminate Hchk_none].
    exists st0. split; [reflexivity|].
    split.
    - destruct (async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                  (cp_async_loop_body_no_barrier 3) st0); [discriminate | reflexivity].
    - unfold cp_async_loop_body_no_barrier. cbn [async_seq fold_right].
      eapply ExecSeqOk; [apply ExecNvvm; reflexivity|].
      assert (Hw_ok : exists st1,
        run_actions_outcome st0
          (lower_nvvm_op (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
             (NvvmCpAsyncWaitGroup 0)) = ExecOk st1 /\
        run_actions_outcome st1
          (lower_nvvm_op (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
             (NvvmLdMatrix "%frag_a" (mk_smem_slot_ref 0 1) 4 false)) = ExecErr).
      { assert (Hcomp :
          match async_check (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                  (cp_async_prologue 3) (cp_async_init_state 3) with
          | Some [s0] =>
              match run_actions_outcome s0
                      (lower_nvvm_op (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                         (NvvmCpAsyncWaitGroup 0)) with
              | ExecOk s1 =>
                  run_actions_outcome s1
                    (lower_nvvm_op (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                       (NvvmLdMatrix "%frag_a" (mk_smem_slot_ref 0 1) 4 false))
              | _ => ExecBlocked
              end
          | _ => ExecBlocked
          end = ExecErr) by (vm_compute; reflexivity).
        rewrite Echk in Hcomp.
        destruct (run_actions_outcome st0
                    (lower_nvvm_op (cp_async_ring_cfg 3) [RoleT0; RoleT1] false 0
                       (NvvmCpAsyncWaitGroup 0))) as [st1| |] eqn:Ew;
          [| discriminate | discriminate].
        exists st1. split; [reflexivity | exact Hcomp]. }
      destruct Hw_ok as [st1 [Hw1 Hld_err]].
      eapply ExecSeqOk; [apply ExecNvvm; exact Hw1|].
      apply ExecSeqErr. apply ExecNvvm. exact Hld_err.
  Qed.

End CpAsyncRingProof.

(** * Part 1b: Genuinely Concurrent [CpAsyncRing] *)

Section CpAsyncConcurrent.

  (** *** Per-role concurrent programs *)

  Definition cp_bar : epoch_action := ActBarSync 0 [RoleT0; RoleT1] 128.

  Definition cp_own (stages r t : nat) : slot_id := r * stages + t mod stages.

  Definition cp_rd (stages r k : nat) : list epoch_action :=
    [ActGenericRead r (cp_own stages 0 k); ActGenericRead r (cp_own stages 1 k)].

  Definition cp_mid (stages : nat) (dec : nat -> bool) (r k : nat) : list epoch_action :=
    (if dec k then [ActCpAsyncIssue r (cp_own stages r (k + (stages - 1)))] else []) ++
    [ActCpAsyncCommit r].

  Definition cp_fill (stages r : nat) : list epoch_action :=
    flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r])
      (seq 0 (stages - 1)).

  Definition cp_pro_acts (stages r : nat) : list epoch_action :=
    [ActGenericWrite r (cp_own stages r (stages - 1))] ++ cp_fill stages r ++
    [ActCpAsyncWait r (stages - 2); cp_bar] ++ cp_rd stages r 0.

  Definition cp_body_acts (stages : nat) (dec : nat -> bool) (r k : nat) : list epoch_action :=
    [ActCpAsyncWait r (stages - 3); cp_bar] ++ cp_rd stages r (k + 1) ++ cp_mid stages dec r k.

  Definition cp_drain_acts (r : nat) : list epoch_action :=
    [ActCpAsyncWait r 0; cp_bar].

  Definition cp_role_prog (stages n : nat) (dec : nat -> bool) (r : nat) : list epoch_action :=
    cp_pro_acts stages r ++ concat (map (cp_body_acts stages dec r) (seq 0 n)) ++
    cp_drain_acts r.

  (** [dec k] is the [%wfull] decision of loop iteration [k]. *)
  Definition cp_async_conc_pcs (stages n : nat) (dec : nat -> bool) : role_pcs :=
    [(RoleT0, cp_role_prog stages n dec RoleT0); (RoleT1, cp_role_prog stages n dec RoleT1)].

  (** *** The concurrent programs are the projection of the typed program *)

  Definition cp_loop_path : list nat := [1; 0].
  Definition cp_branch_path (k : nat) : list nat := [1; 0; k; 1; 1; 1; 1; 1; 0].

  Lemma stmt_trace_seq : forall T bo tc cfg roles el it p s1 s2,
    stmt_trace T bo tc cfg roles el it p (AsyncSeq s1 s2) =
    stmt_trace T bo tc cfg roles el it (p ++ [0]) s1 ++
    stmt_trace T bo tc cfg roles el it (p ++ [1]) s2.
  Proof. reflexivity. Qed.

  Lemma async_seq_cons : forall x l, async_seq (x :: l) = AsyncSeq x (async_seq l).
  Proof. reflexivity. Qed.

  Lemma cp_stage_issue_proj : forall stages bo tc p j r, r < 2 ->
    proj_role r (stmt_trace cp_async_threads bo tc (cp_async_ring_cfg stages)
                   [RoleT0; RoleT1] false 0 p (cp_async_stage_issue j)) =
    [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r].
  Proof. intros stages bo tc p j r Hr. destruct r as [|[|r]]; [reflexivity | reflexivity | lia]. Qed.

  Lemma cp_fill_proj : forall stages bo tc r m a p rest, r < 2 ->
    proj_role r (stmt_trace cp_async_threads bo tc (cp_async_ring_cfg stages)
                   [RoleT0; RoleT1] false 0 p
                   (async_seq (map cp_async_stage_issue (seq a m) ++ rest))) =
    flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r]) (seq a m) ++
    proj_role r (stmt_trace cp_async_threads bo tc (cp_async_ring_cfg stages)
                   [RoleT0; RoleT1] false 0 (p ++ repeat 1 m) (async_seq rest)).
  Proof.
    intros stages bo tc r m. induction m as [|m IH]; intros a p rest Hr.
    - simpl. rewrite app_nil_r. reflexivity.
    - cbn [seq map app]. rewrite async_seq_cons.
      rewrite stmt_trace_seq, proj_role_app, cp_stage_issue_proj by exact Hr.
      rewrite IH by exact Hr. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma cp_pro_proj : forall stages bo tc r, r < 2 ->
    proj_role r (stmt_trace cp_async_threads bo tc (cp_async_ring_cfg stages)
                   [RoleT0; RoleT1] false 0 [0] (cp_async_prologue stages)) =
    cp_pro_acts stages r.
  Proof.
    intros stages bo tc r Hr. unfold cp_async_prologue.
    cbn [app]. rewrite async_seq_cons.
    rewrite stmt_trace_seq, proj_role_app, cp_fill_proj by exact Hr.
    unfold cp_pro_acts, cp_fill.
    destruct r as [|[|r]]; [reflexivity | reflexivity | lia].
  Qed.

  Lemma cp_body_proj : forall stages bo tc r i, r < 2 ->
    proj_role r (stmt_trace cp_async_threads bo tc (cp_async_ring_cfg stages)
                   [RoleT0; RoleT1] false i (cp_loop_path ++ [i]) (cp_async_loop_body stages)) =
    cp_body_acts stages (fun k => bo (cp_branch_path k)) r i.
  Proof.
    intros stages bo tc r i Hr. unfold cp_body_acts, cp_mid, cp_branch_path.
    simpl. destruct (bo _); destruct r as [|[|r]]; try reflexivity; lia.
  Qed.

  Lemma cp_prog_proj : forall stages bo tc r, r < 2 ->
    proj_role r (stmt_trace cp_async_threads bo tc (cp_async_ring_cfg stages)
                   [RoleT0; RoleT1] false 0 [] (cp_async_ring_program stages)) =
    cp_role_prog stages (tc cp_loop_path) (fun k => bo (cp_branch_path k)) r.
  Proof.
    intros stages bo tc r Hr. unfold cp_async_ring_program.
    rewrite !async_seq_cons, !stmt_trace_seq, !proj_role_app.
    cbn [app]. rewrite cp_pro_proj by exact Hr.
    unfold cp_role_prog. f_equal.
    rewrite for_trace_unfold, proj_role_concat, map_map, Nat.sub_0_r.
    f_equal.
    - f_equal. apply map_ext. intros i. apply cp_body_proj. exact Hr.
    - destruct r as [|[|r]]; [reflexivity | reflexivity | lia].
  Qed.

  (** For EVERY branch / trip-count oracle, the projection of the typed
      [cp_async_ring_program] onto [RoleT0] and [RoleT1] is
      [cp_async_conc_pcs] with trip count [tc cp_loop_path] and per-iteration
      [%wfull] decision [bo (cp_branch_path k)]. *)
  Theorem cp_async_program_projection : forall stages bo tc,
    stmt_role_pcs cp_async_threads bo tc (cp_async_ring_cfg stages)
      [RoleT0; RoleT1] [RoleT0; RoleT1] false 0 (cp_async_ring_program stages) =
    cp_async_conc_pcs stages (tc cp_loop_path) (fun k => bo (cp_branch_path k)).
  Proof.
    intros stages bo tc. unfold stmt_role_pcs, cp_async_conc_pcs. cbn [pcs_of map].
    rewrite !cp_prog_proj by (cbv; lia). reflexivity.
  Qed.

End CpAsyncConcurrent.

Section CpAsyncConcurrentSegments.

  (** *** Barrier-delimited segments of a role program

      Segment [0] is the prologue up to the first barrier; segment [S k]
      starts after barrier [k]: the [ldmatrix] reads of chunk [k], the
      issue/commit of loop iteration [k - 1] (for [k >= 1]) and the next
      [wait_group] (of iteration [k], or of the drain when [k = n]). *)

  Definition cp_wk (stages n j : nat) : nat := if Nat.eqb j n then 0 else stages - 3.

  Definition cp_open (stages : nat) (dec : nat -> bool) (r k : nat) : list epoch_action :=
    match k with
    | 0 => cp_rd stages r 0
    | S k' => cp_rd stages r (k' + 1) ++ cp_mid stages dec r k'
    end.

  Definition cp_seg (stages n : nat) (dec : nat -> bool) (r g : nat) : list epoch_action :=
    match g with
    | 0 => [ActGenericWrite r (cp_own stages r (stages - 1))] ++ cp_fill stages r ++
           [ActCpAsyncWait r (stages - 2)]
    | S k => cp_open stages dec r k ++ [ActCpAsyncWait r (cp_wk stages n k)]
    end.

  Definition cp_segs_from (stages n : nat) (dec : nat -> bool) (r g : nat) : list epoch_action :=
    concat (map (fun g' => cp_seg stages n dec r g' ++ [cp_bar]) (seq g (S (S n) - g))).

  Definition cp_rest (stages n : nat) (dec : nat -> bool) (r g p : nat) : list epoch_action :=
    skipn p (cp_seg stages n dec r g) ++ cp_bar :: cp_segs_from stages n dec r (S g).

  Lemma cp_tail_segs : forall stages n dec r m k, k + m = n ->
    cp_open stages dec r k ++ concat (map (cp_body_acts stages dec r) (seq k m)) ++ cp_drain_acts r =
    concat (map (fun g' => cp_seg stages n dec r g' ++ [cp_bar]) (seq (S k) (S m))).
  Proof.
    intros stages n dec r m. induction m as [|m IH]; intros k Hk.
    - cbn [seq map concat]. unfold cp_seg, cp_wk.
      replace (Nat.eqb k n) with true by (symmetry; apply Nat.eqb_eq; lia).
      unfold cp_drain_acts. rewrite !app_nil_r, <- !app_assoc. reflexivity.
    - replace (seq k (S m)) with (k :: seq (S k) m) by reflexivity.
      replace (seq (S k) (S (S m))) with (S k :: seq (S (S k)) (S m)) by reflexivity.
      rewrite !map_cons, !concat_cons, <- (IH (S k)) by lia.
      unfold cp_seg at 1, cp_wk, cp_body_acts.
      replace (Nat.eqb k n) with false by (symmetry; apply Nat.eqb_neq; lia).
      cbn [cp_open]. rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma cp_role_prog_rest : forall stages n dec r,
    cp_role_prog stages n dec r = cp_rest stages n dec r 0 0.
  Proof.
    intros stages n dec r. unfold cp_role_prog, cp_rest, cp_segs_from.
    replace (S (S n) - 1) with (S n) by lia.
    rewrite <- (cp_tail_segs stages n dec r n 0) by lia.
    unfold cp_pro_acts, cp_seg. cbn [skipn cp_open]. rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma cp_segs_from_cons : forall stages n dec r g, g <= S n ->
    cp_segs_from stages n dec r g =
    cp_seg stages n dec r g ++ cp_bar :: cp_segs_from stages n dec r (S g).
  Proof.
    intros stages n dec r g Hg. unfold cp_segs_from.
    replace (S (S n) - g) with (S (S (S n) - S g)) by lia.
    cbn [seq map concat]. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma cp_segs_from_end : forall stages n dec r,
    cp_segs_from stages n dec r (S (S n)) = [].
  Proof. intros. unfold cp_segs_from. rewrite Nat.sub_diag. reflexivity. Qed.

  (** *** Abstract cp.async queue of a role along its segment *)

  Definition cp_abs (qp : list (list slot_id) * list slot_id) (a : epoch_action)
    : list (list slot_id) * list slot_id :=
    match a with
    | ActCpAsyncIssue _ x => (fst qp, x :: snd qp)
    | ActCpAsyncCommit _ => (fst qp ++ [snd qp], [])
    | ActCpAsyncWait _ keep => (skipn (length (fst qp) - keep) (fst qp), snd qp)
    | _ => qp
    end.

  (** Group committed for global chunk [t]: chunks [< stages - 1] are the
      prologue fills; chunk [k + (stages - 1)] is issued by iteration [k]
      iff [dec k]. *)
  Definition cp_grp (stages : nat) (dec : nat -> bool) (r t : nat) : list slot_id :=
    if t <? stages - 1 then [cp_own stages r t]
    else if dec (t - (stages - 1)) then [cp_own stages r t] else [].

  Definition cp_qstart (stages : nat) (dec : nat -> bool) (r g : nat) : list (list slot_id) :=
    match g with
    | 0 => []
    | 1 => map (cp_grp stages dec r) (seq 1 (stages - 2))
    | S (S k) => map (cp_grp stages dec r) (seq (k + 2) (stages - 3))
    end.

  Definition cp_qp (stages n : nat) (dec : nat -> bool) (r g p : nat)
    : list (list slot_id) * list slot_id :=
    fold_left cp_abs (firstn p (cp_seg stages n dec r g)) (cp_qstart stages dec r g, []).

  Lemma firstn_S_nth : forall A (l : list A) p d,
    p < length l -> firstn (S p) l = firstn p l ++ [nth p l d].
  Proof.
    intros A l. induction l as [|a l IH]; intros [|p] d Hp; simpl in *; try lia.
    - reflexivity.
    - rewrite (IH p d) by lia. reflexivity.
  Qed.

  Lemma skipn_S_nth : forall A (l : list A) p d,
    p < length l -> skipn p l = nth p l d :: skipn (S p) l.
  Proof.
    intros A l. induction l as [|a l IH]; intros [|p] d Hp; simpl in *; try lia.
    - reflexivity.
    - apply IH. lia.
  Qed.

  Lemma cp_qp_S : forall stages n dec r g p,
    p < length (cp_seg stages n dec r g) ->
    cp_qp stages n dec r g (S p) =
    cp_abs (cp_qp stages n dec r g p) (nth p (cp_seg stages n dec r g) cp_bar).
  Proof.
    intros. unfold cp_qp. rewrite (firstn_S_nth _ _ p cp_bar) by assumption.
    rewrite fold_left_app. reflexivity.
  Qed.

  Lemma cp_fill_fold : forall stages r m a q,
    fold_left cp_abs
      (flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r]) (seq a m))
      (q, []) =
    (q ++ map (fun j => [cp_own stages r j]) (seq a m), []).
  Proof.
    intros stages r m. induction m as [|m IH]; intros a q; simpl.
    - rewrite app_nil_r. reflexivity.
    - rewrite IH. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma length_cp_fill : forall stages r, length (cp_fill stages r) = 2 * (stages - 1).
  Proof.
    intros stages r. unfold cp_fill.
    assert (H : forall m a, length (flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j);
                                                      ActCpAsyncCommit r]) (seq a m)) = 2 * m).
    { induction m as [|m IH]; intros a; simpl; [reflexivity|]. rewrite IH. lia. }
    apply H.
  Qed.

  Lemma length_cp_seg0 : forall stages n dec r, stages >= 1 ->
    length (cp_seg stages n dec r 0) = 2 * stages.
  Proof.
    intros stages n dec r Hs. unfold cp_seg. rewrite !length_app, length_cp_fill. simpl. lia.
  Qed.

  Lemma map_grp_prologue : forall stages dec r a m, a + m <= stages - 1 ->
    map (fun j => [cp_own stages r j]) (seq a m) = map (cp_grp stages dec r) (seq a m).
  Proof.
    intros stages dec r a m Ham. apply map_ext_in. intros t Ht. apply in_seq in Ht.
    unfold cp_grp. replace (t <? stages - 1) with true by (symmetry; apply Nat.ltb_lt; lia).
    reflexivity.
  Qed.

  Lemma cp_grp_iter : forall stages dec r k,
    cp_grp stages dec r (k + (stages - 1)) =
    if dec k then [cp_own stages r (k + (stages - 1))] else [].
  Proof.
    intros stages dec r k. unfold cp_grp.
    replace (k + (stages - 1) <? stages - 1) with false by (symmetry; apply Nat.ltb_ge; lia).
    rewrite Nat.add_sub. reflexivity.
  Qed.

  (** End-of-segment queue: every non-final segment hands over [cp_qstart]. *)
  Lemma cp_seg_end : forall stages n dec r g, stages >= 3 -> g <= n ->
    fold_left cp_abs (cp_seg stages n dec r g) (cp_qstart stages dec r g, []) =
    (cp_qstart stages dec r (S g), []).
  Proof.
    intros stages n dec r g Hs Hg.
    destruct g as [|[|k]].
    - unfold cp_seg. rewrite !fold_left_app. cbn [fold_left cp_abs cp_qstart fst snd].
      unfold cp_fill. rewrite cp_fill_fold. cbn [app fst snd].
      rewrite length_map, length_seq.
      replace (stages - 1 - (stages - 2)) with 1 by lia.
      replace (stages - 1) with (S (stages - 2)) by lia. cbn [seq map skipn].
      rewrite (map_grp_prologue stages dec r 1 (stages - 2)) by lia. reflexivity.
    - unfold cp_seg, cp_open, cp_rd, cp_wk. cbn [fold_left app cp_abs cp_qstart fst snd].
      replace (Nat.eqb 0 n) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite length_map, length_seq.
      replace (stages - 2 - (stages - 3)) with 1 by lia.
      replace (stages - 2) with (S (stages - 3)) by lia. reflexivity.
    - unfold cp_seg, cp_open, cp_wk.
      replace (Nat.eqb (S k) n) with false by (symmetry; apply Nat.eqb_neq; lia).
      assert (Hmid : forall q,
        fold_left cp_abs (cp_mid stages dec r k) (q, []) =
        (q ++ [cp_grp stages dec r (k + (stages - 1))], [])).
      { intros q. unfold cp_mid. rewrite cp_grp_iter. destruct (dec k); reflexivity. }
      rewrite <- app_assoc, fold_left_app.
      change (fold_left cp_abs (cp_rd stages r (k + 1))
                (cp_qstart stages dec r (S (S k)), @nil slot_id))
        with (cp_qstart stages dec r (S (S k)), @nil slot_id).
      rewrite fold_left_app, Hmid. cbn [fold_left cp_abs fst snd cp_qstart].
      rewrite length_app, length_map, length_seq. cbn [length].
      replace (stages - 3 + 1 - (stages - 3)) with 1 by lia.
      replace (map (cp_grp stages dec r) (seq (k + 2) (stages - 3)) ++
               [cp_grp stages dec r (k + (stages - 1))])
        with (map (cp_grp stages dec r) (seq (k + 2) (S (stages - 3)))).
      + cbn [seq map skipn]. replace (S (k + 2)) with (S k + 2) by lia. reflexivity.
      + rewrite seq_S, map_app. cbn [map].
        replace (k + 2 + (stages - 3)) with (k + (stages - 1)) by lia. reflexivity.
  Qed.

  (** *** Slot arithmetic *)

  Lemma cp_own_lt : forall stages r t, stages > 0 -> r < 2 -> cp_own stages r t < 2 * stages.
  Proof.
    intros stages r t Hs Hr. unfold cp_own.
    pose proof (Nat.mod_upper_bound t stages ltac:(lia)). destruct r as [|[|]]; lia.
  Qed.

  Lemma cp_slot_role_own : forall stages r t, stages > 0 -> r < 2 ->
    cp_slot_role stages (cp_own stages r t) = r.
  Proof.
    intros stages r t Hs Hr. unfold cp_slot_role, cp_own.
    pose proof (Nat.mod_upper_bound t stages ltac:(lia)).
    destruct r as [|[|]]; [| |lia].
    - replace (0 * stages + t mod stages <? stages) with true by (symmetry; apply Nat.ltb_lt; lia).
      reflexivity.
    - replace (1 * stages + t mod stages <? stages) with false by (symmetry; apply Nat.ltb_ge; lia).
      reflexivity.
  Qed.

  Lemma cp_own_inj : forall stages r r' t t', stages > 0 -> r < 2 -> r' < 2 ->
    cp_own stages r t = cp_own stages r' t' -> r = r' /\ t mod stages = t' mod stages.
  Proof.
    intros stages r r' t t' Hs Hr Hr' H. unfold cp_own in H.
    pose proof (Nat.mod_upper_bound t stages ltac:(lia)).
    pose proof (Nat.mod_upper_bound t' stages ltac:(lia)).
    destruct r as [|[|]]; destruct r' as [|[|]]; try lia; split; lia.
  Qed.

  Lemma cp_mod_window : forall stages c t, stages >= 3 -> c < t -> t < c + stages ->
    t mod stages <> c mod stages.
  Proof.
    intros stages c t Hs H1 H2 Heq.
    apply (mod_add_distinct stages c 0 (t - c)); try lia.
    rewrite Nat.add_0_r. replace (c + (t - c)) with t by lia. symmetry. exact Heq.
  Qed.

  Lemma cp_own_ne_window : forall stages r r' c t, stages >= 3 -> r < 2 -> r' < 2 ->
    c < t -> t < c + stages -> cp_own stages r t <> cp_own stages r' c.
  Proof.
    intros stages r r' c t Hs Hr Hr' H1 H2 Heq.
    apply cp_own_inj in Heq as [_ Hm]; try lia.
    exact (cp_mod_window stages c t Hs H1 H2 Hm).
  Qed.

  Lemma cp_grp_in : forall stages dec r t X, In X (cp_grp stages dec r t) -> X = cp_own stages r t.
  Proof.
    intros stages dec r t X H. unfold cp_grp in H.
    destruct (t <? stages - 1); [destruct H as [<-|[]]; reflexivity|].
    destruct (dec _); [destruct H as [<-|[]]; reflexivity | destruct H].
  Qed.

  Lemma cp_qstart_window : forall stages dec r a m X,
    In X (concat (map (cp_grp stages dec r) (seq a m))) ->
    exists t, a <= t < a + m /\ X = cp_own stages r t.
  Proof.
    intros stages dec r a m X H. apply in_concat in H as [l [Hl Hx]].
    apply in_map_iff in Hl as [t [<- Ht]]. apply in_seq in Ht.
    exists t. split; [lia | eapply cp_grp_in; exact Hx].
  Qed.

  Lemma cp_qstart_read_free : forall stages dec r g, stages >= 3 -> r < 2 ->
    ~ In (cp_own stages r g) (concat (cp_qstart stages dec r (S g))).
  Proof.
    intros stages dec r g Hs Hr Hin.
    destruct g as [|k]; cbn [cp_qstart] in Hin;
      apply cp_qstart_window in Hin as [t [Ht Heq]];
      [ apply (cp_own_ne_window stages r r 0 t) | apply (cp_own_ne_window stages r r (S k) t) ];
      try lia; exact (eq_sym Heq).
  Qed.

  Lemma cp_qstart_issue_free : forall stages dec r k, stages >= 3 -> r < 2 ->
    ~ In (cp_own stages r (k + (stages - 1))) (concat (cp_qstart stages dec r (S (S k)))).
  Proof.
    intros stages dec r k Hs Hr Hin. cbn [cp_qstart] in Hin.
    apply cp_qstart_window in Hin as [t [Ht Heq]].
    apply (cp_own_ne_window stages r r t (k + (stages - 1))); try lia; exact Heq.
  Qed.

  Lemma cp_read_ne_issue : forall stages r r' k, stages >= 3 -> r < 2 -> r' < 2 ->
    cp_own stages r' (S k) <> cp_own stages r (k + (stages - 1)).
  Proof.
    intros stages r r' k Hs Hr Hr' Heq.
    apply (cp_own_ne_window stages r r' (S k) (k + (stages - 1))); try lia;
    exact (eq_sym Heq).
  Qed.

End CpAsyncConcurrentSegments.

Section CpAsyncConcurrentInv.

  (** *** Concurrent ring invariant

      The invariant is indexed by the current segment [g] (both roles are
      in segment [g]: a barrier only fires when both reached it), each
      role's position [pos r] inside its segment (the roles move
      independently between barriers), and the vector clock [V] both roles
      shared right after the last barrier ([vc_empty] in segment [0]). *)

  Definition cp_vc (st : epoch_state) (r : role_id) : vclock := rs_vc (es_roles st r).

  Definition cp_queued (st : epoch_state) (r : role_id) : list slot_id :=
    rs_cp_pending (es_roles st r) ++ concat (rs_cp_queue (es_roles st r)).

  (** Own slots role [r] already wrote or issued in segment [0] at position [p]. *)
  Definition cp_touched0 (stages r p X : nat) : Prop :=
    (X = cp_own stages r (stages - 1) /\ 1 <= p) \/
    (exists j, j < stages - 1 /\ X = cp_own stages r j /\ 2 + 2 * j <= p).

  Definition cp_bounded (st : epoch_state) (sl : slot_record) : Prop :=
    (forall w e, sl_writer sl = Some (w, e) -> w < 2 /\ e <= cp_vc st w w) /\
    (forall w e, In (w, e) (sl_readers sl) -> w < 2 /\ e <= cp_vc st w w).

  Definition cp_owner_ok (st : epoch_state) (o X : nat) : Prop :=
    (In X (cp_queued st o) -> sl_owner (es_slots st X) = OwnerCpAsync o) /\
    (~ In X (cp_queued st o) -> sl_owner (es_slots st X) = OwnerNone).

  Definition cp_settled (sl : slot_record) : Prop :=
    (exists we, sl_writer sl = Some we) /\ proxy_generic_ok (sl_proxy sl) = true.

  Definition cp_hb (V : vclock) (sl : slot_record) : Prop :=
    slot_writer_happens_before V sl = true /\ slot_readers_happen_before V sl = true.

  (** Fields of every role that the [cp.async] ring never touches. *)
  Definition cp_nil_other (st : epoch_state) : Prop :=
    forall r, rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = [] /\
      rs_wgmma_pending_regs (es_roles st r) = [] /\ rs_bulk_queue (es_roles st r) = [] /\
      rs_bulk_pending (es_roles st r) = [].

  Record cp_seg_inv (stages n : nat) (dec : nat -> bool) (g : nat) (pos : nat -> nat)
      (V : vclock) (st : epoch_state) : Prop := {
    ci_nroles : es_n_roles st = 2;
    ci_nslots : es_n_slots st = 2 * stages;
    ci_threads : es_role_threads st = cp_async_threads;
    ci_mbars : forall m, es_mbars st m = None;
    ci_V : forall r x, r < 2 -> V x <= cp_vc st r x;
    ci_queue : forall r, r < 2 ->
      (rs_cp_queue (es_roles st r), rs_cp_pending (es_roles st r)) =
      cp_qp stages n dec r g (pos r);
    ci_E : forall X, cp_bounded st (es_slots st X);
    ci_Q : forall X, X < 2 * stages -> cp_owner_ok st (cp_slot_role stages X) X;
    ci_P : forall X, X < 2 * stages -> ~ In X (cp_queued st (cp_slot_role stages X)) ->
      (1 <= g \/ cp_touched0 stages (cp_slot_role stages X) (pos (cp_slot_role stages X)) X) ->
      cp_settled (es_slots st X);
    ci_F : g = 0 -> forall X, X < 2 * stages ->
      ~ cp_touched0 stages (cp_slot_role stages X) (pos (cp_slot_role stages X)) X ->
      es_slots st X = empty_slot_record;
    ci_Rd : forall k r', g = S k -> r' < 2 ->
      ~ In (cp_own stages r' k) (cp_queued st r') /\
      slot_has_visible_writer V (es_slots st (cp_own stages r' k)) = true;
    ci_H : forall k r, g = S (S k) -> r < 2 -> dec k = true -> pos r <= 2 ->
      ~ In (cp_own stages r (k + (stages - 1))) (cp_queued st r) /\
      cp_hb V (es_slots st (cp_own stages r (k + (stages - 1))));
    ci_X : cp_bar0 st /\ cp_nil_other st
  }.

  Definition cp_upd (pos : nat -> nat) (r : nat) : nat -> nat :=
    fun r' => if Nat.eqb r' r then S (pos r) else pos r'.

  Lemma cp_upd_same : forall pos r, cp_upd pos r r = S (pos r).
  Proof. intros. unfold cp_upd. rewrite Nat.eqb_refl. reflexivity. Qed.

  Lemma cp_upd_other : forall pos r r', r' <> r -> cp_upd pos r r' = pos r'.
  Proof. intros. unfold cp_upd. destruct (Nat.eqb_spec r' r); [contradiction | reflexivity]. Qed.

  (** *** Generic facts *)

  Lemma epoch_pair_add_bound : forall (f : nat -> nat) r e0 ps,
    r < 2 -> e0 <= f r ->
    (forall w e, In (w, e) ps -> w < 2 /\ e <= f w) ->
    forall w e, In (w, e) (epoch_pair_add r e0 ps) -> w < 2 /\ e <= f w.
  Proof.
    intros f r e0 ps Hr He0 Hps. induction ps as [|[r1 e1] rest IH]; simpl; intros w e Hin.
    - destruct Hin as [Heq|[]]. inversion Heq; subst. split; assumption.
    - destruct (Nat.eqb_spec r1 r) as [Hr1|Hne]; [subst r1|].
      + destruct Hin as [Heq|Hin].
        * inversion Heq; subst. destruct (Hps w e1 (or_introl eq_refl)) as [_ H1]. split; [exact Hr | lia].
        * apply Hps. right. exact Hin.
      + destruct Hin as [Heq|Hin].
        * inversion Heq; subst. apply Hps. left. reflexivity.
        * apply IH; [intros w' e' H'; apply Hps; right; exact H' | exact Hin].
  Qed.

  Lemma cp_bounded_mono : forall st st' sl,
    (forall w, cp_vc st w w <= cp_vc st' w w) ->
    cp_bounded st sl -> cp_bounded st' sl.
  Proof.
    intros st st' sl Hle [Hw Hr]. split.
    - intros w e H. destruct (Hw w e H). specialize (Hle w). split; [assumption | lia].
    - intros w e H. destruct (Hr w e H). specialize (Hle w). split; [assumption | lia].
  Qed.

  Lemma cp_touched0_mono : forall stages r p p' X, p <= p' ->
    cp_touched0 stages r p X -> cp_touched0 stages r p' X.
  Proof.
    intros stages r p p' X Hle [[H1 H2]|[j [Hj [H1 H2]]]]; [left | right].
    - split; [exact H1 | lia].
    - exists j. split; [exact Hj | split; [exact H1 | lia]].
  Qed.

  Lemma cp_touched0_zero : forall stages r X, ~ cp_touched0 stages r 0 X.
  Proof. intros stages r X [[_ H]|[j [_ [_ H]]]]; lia. Qed.

  Lemma cp_own_small : forall stages r j, stages > 0 -> j < stages ->
    cp_own stages r j = r * stages + j.
  Proof. intros. unfold cp_own. rewrite Nat.mod_small by assumption. reflexivity. Qed.

  Lemma cp_touched0_own : forall stages r j p, stages >= 3 -> r < 2 -> j < stages - 1 ->
    cp_touched0 stages r p (cp_own stages r j) -> 2 + 2 * j <= p.
  Proof.
    intros stages r j p Hs Hr Hj [[H1 _]|[j' [Hj' [H1 H2]]]].
    - rewrite !cp_own_small in H1 by lia. lia.
    - rewrite !cp_own_small in H1 by lia. assert (j = j') by lia. subst. exact H2.
  Qed.

  Lemma cp_vc_inc_le : forall vc r x, vc x <= vc_inc r vc x.
  Proof. intros. apply vc_inc_le. Qed.

  Lemma in_queued_commit : forall (X : slot_id) (q : list (list slot_id)) (pd : list slot_id),
    In X (@nil slot_id ++ concat (q ++ [pd])) <-> In X (pd ++ concat q).
  Proof.
    intros X q pd. rewrite concat_app. simpl. rewrite app_nil_r.
    rewrite !in_app_iff. tauto.
  Qed.

  Lemma in_skipn_concat : forall X m (q : list (list slot_id)),
    In X (concat (skipn m q)) -> In X (concat q).
  Proof.
    intros X m q H. rewrite <- (firstn_skipn m q), concat_app, in_app_iff. right. exact H.
  Qed.

  Lemma in_concat_split : forall X m (q : list (list slot_id)),
    In X (concat q) -> In X (concat (firstn m q)) \/ In X (concat (skipn m q)).
  Proof.
    intros X m q H. rewrite <- (firstn_skipn m q), concat_app, in_app_iff in H. exact H.
  Qed.

  Definition cp_owner_is (r : role_id) (o : async_owner) : bool :=
    match o with OwnerCpAsync r' => Nat.eqb r' r | _ => false end.

  Definition cp_retired_rec (r e : nat) : slot_record :=
    mk_slot_record (Some (r, e)) [] VisGeneric OwnerNone.

  Definition cp_wait_f (still : list slot_id) (r e : nat) (acc : epoch_state) (s : slot_id)
    : epoch_state :=
    if nat_in_list s still then acc
    else match sl_owner (es_slots acc s) with
         | OwnerCpAsync r' =>
             if Nat.eqb r' r
             then upd_slot acc s (mk_slot_record (Some (r, e)) [] VisGeneric OwnerNone)
             else acc
         | _ => acc
         end.

  Lemma cp_wait_f_step : forall still r e acc s0,
    let acc1 := cp_wait_f still r e acc s0 in
    es_n_roles acc1 = es_n_roles acc /\ es_n_slots acc1 = es_n_slots acc /\
    es_role_threads acc1 = es_role_threads acc /\ es_roles acc1 = es_roles acc /\
    es_mbars acc1 = es_mbars acc /\
    (forall X, es_slots acc1 X =
       if (Nat.eqb X s0 && negb (nat_in_list s0 still) &&
           cp_owner_is r (sl_owner (es_slots acc s0)))%bool
       then cp_retired_rec r e else es_slots acc X).
  Proof.
    intros still r e acc s0 acc1. unfold acc1, cp_wait_f.
    destruct (nat_in_list s0 still); simpl.
    - repeat split; try (intros; rewrite ?andb_false_r; reflexivity).
    - destruct (sl_owner (es_slots acc s0)) as [|r'| | | |]; simpl;
        try (repeat split; try (intros; rewrite ?andb_false_r; reflexivity); fail).
      destruct (Nat.eqb_spec r' r) as [->|Hne]; simpl.
      + repeat split; try reflexivity. intros X. rewrite andb_true_r.
        destruct (Nat.eqb_spec X s0); reflexivity.
      + repeat split; try reflexivity. intros X. rewrite andb_false_r. reflexivity.
  Qed.

  Lemma cp_wait_fold : forall L still r e (acc : epoch_state),
    let st' := fold_left (cp_wait_f still r e) L acc in
    es_n_roles st' = es_n_roles acc /\ es_n_slots st' = es_n_slots acc /\
    es_role_threads st' = es_role_threads acc /\ es_roles st' = es_roles acc /\
    es_mbars st' = es_mbars acc /\
    (forall X, es_slots st' X =
       if (nat_in_list X L && negb (nat_in_list X still) &&
           cp_owner_is r (sl_owner (es_slots acc X)))%bool
       then cp_retired_rec r e else es_slots acc X).
  Proof.
    intros L still r e. induction L as [|s0 L IH]; intros acc st'; unfold st'.
    - simpl. repeat split; try (intros; reflexivity).
    - cbn [fold_left].
      destruct (cp_wait_f_step still r e acc s0) as [B1 [B2 [B3 [B4 [B5 B6]]]]].
      destruct (IH (cp_wait_f still r e acc s0)) as [A1 [A2 [A3 [A4 [A5 A6]]]]].
      repeat split; try congruence.
      intros X. rewrite A6, B6.
      replace (nat_in_list X (s0 :: L)) with (Nat.eqb X s0 || nat_in_list X L)%bool by reflexivity.
      destruct (Nat.eqb_spec X s0) as [->|Hne]; simpl.
      + rewrite ?Nat.eqb_refl.
        destruct (nat_in_list s0 still) eqn:E1;
          destruct (cp_owner_is r (sl_owner (es_slots acc s0))) eqn:E2;
          destruct (nat_in_list s0 L) eqn:E3; simpl; rewrite ?E2; reflexivity.
      + replace (Nat.eqb X s0) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        reflexivity.
  Qed.

End CpAsyncConcurrentInv.

Section CpAsyncConcurrentSteps.

  (** *** Exact effect of each ring action *)

  Lemma cp_wf_local : forall st r, r < es_n_roles st -> role_ok st r = true.
  Proof. intros. unfold role_ok. apply Nat.ltb_lt. assumption. Qed.

  Lemma cp_wf_slot : forall st X, X < es_n_slots st -> slot_ok st X = true.
  Proof. intros. unfold slot_ok. apply Nat.ltb_lt. assumption. Qed.

  Lemma cp_step_read : forall st r X,
    roles_layout_ok st = true ->
    r < es_n_roles st -> X < es_n_slots st ->
    proxy_generic_ok (sl_proxy (es_slots st X)) = true ->
    sl_owner (es_slots st X) = OwnerNone ->
    slot_has_visible_writer (cp_vc st r) (es_slots st X) = true ->
    epoch_step st (ActGenericRead r X) =
    Some (upd_slot (upd_role (set_unfenced st (unfenced_add r X (es_unfenced st))) r (set_role_vc (es_roles st r) (vc_inc r (cp_vc st r)))) X
            (mk_slot_record (sl_writer (es_slots st X))
               (epoch_pair_add r (vc_inc r (cp_vc st r) r) (sl_readers (es_slots st X)))
               (sl_proxy (es_slots st X)) (sl_owner (es_slots st X)))).
  Proof.
    intros st r X Hl Hr HX Hp Ho Hv. unfold cp_vc in *.
    rewrite epoch_step_unfold_wf
      by (unfold act_wf; rewrite Hl; cbn [andb act_shape_ok]; rewrite cp_wf_local, cp_wf_slot by assumption; reflexivity).
    cbn [epoch_step_core]. rewrite Hp, Hv. rewrite Ho. reflexivity.
  Qed.

  Lemma cp_step_write : forall st r X,
    roles_layout_ok st = true ->
    r < es_n_roles st -> X < es_n_slots st -> es_slots st X = empty_slot_record ->
    epoch_step st (ActGenericWrite r X) =
    Some (upd_slot (upd_role st r (set_role_vc (es_roles st r) (vc_inc r (cp_vc st r)))) X
            (mk_slot_record (Some (r, vc_inc r (cp_vc st r) r)) [] VisGeneric OwnerNone)).
  Proof.
    intros st r X Hl Hr HX He. unfold cp_vc.
    rewrite epoch_step_unfold_wf
      by (unfold act_wf; rewrite Hl; cbn [andb act_shape_ok]; rewrite cp_wf_local, cp_wf_slot by assumption; reflexivity).
    cbn [epoch_step_core]. rewrite He. reflexivity.
  Qed.

  Definition cp_rs_issue (rs : role_state) (X : slot_id) : role_state :=
    mk_role_state (rs_vc rs) (rs_cp_queue rs) (X :: rs_cp_pending rs)
      (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
      (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs).

  Lemma cp_step_issue : forall st r X,
    roles_layout_ok st = true ->
    r < es_n_roles st -> X < es_n_slots st ->
    slot_writable_by (cp_vc st r) (es_slots st X) = true ->
    epoch_step st (ActCpAsyncIssue r X) =
    Some (upd_slot (upd_role st r (cp_rs_issue (es_roles st r) X)) X
            (mk_slot_record (sl_writer (es_slots st X)) (sl_readers (es_slots st X))
               VisNone (OwnerCpAsync r))).
  Proof.
    intros st r X Hl Hr HX Hw. unfold cp_vc in Hw.
    rewrite epoch_step_unfold_wf
      by (unfold act_wf; rewrite Hl; cbn [andb act_shape_ok]; rewrite cp_wf_local, cp_wf_slot by assumption; reflexivity).
    cbn [epoch_step_core]. rewrite Hw. reflexivity.
  Qed.

  Definition cp_rs_commit (rs : role_state) : role_state :=
    mk_role_state (rs_vc rs) (rs_cp_queue rs ++ [rs_cp_pending rs]) []
      (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
      (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs).

  Lemma cp_step_commit : forall st r, roles_layout_ok st = true -> r < es_n_roles st ->
    epoch_step st (ActCpAsyncCommit r) = Some (upd_role st r (cp_rs_commit (es_roles st r))).
  Proof.
    intros st r Hl Hr.
    rewrite epoch_step_unfold_wf by (unfold act_wf; rewrite Hl; cbn [andb act_shape_ok]; rewrite cp_wf_local by assumption; reflexivity).
    reflexivity.
  Qed.

  Definition cp_rs_wait (r : role_id) (rs : role_state) (keep : nat) : role_state :=
    mk_role_state (vc_inc r (rs_vc rs))
      (skipn (length (rs_cp_queue rs) - keep) (rs_cp_queue rs)) (rs_cp_pending rs)
      (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
      (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs).

  Lemma cp_step_wait : forall st r keep, roles_layout_ok st = true -> r < es_n_roles st ->
    let rs := es_roles st r in
    let q := rs_cp_queue rs in
    epoch_step st (ActCpAsyncWait r keep) =
    Some (fold_left
            (cp_wait_f (rs_cp_pending rs ++ concat (skipn (length q - keep) q)) r
               (vc_inc r (rs_vc rs) r))
            (concat (firstn (length q - keep) q))
            (upd_role st r (cp_rs_wait r rs keep))).
  Proof.
    intros st r keep Hl Hr rs q.
    rewrite epoch_step_unfold_wf by (unfold act_wf; rewrite Hl; cbn [andb act_shape_ok]; rewrite cp_wf_local by assumption; reflexivity).
    reflexivity.
  Qed.

  (** *** Invariant preservation, one lemma per action kind *)

  Ltac ci_destruct H :=
    destruct H as [Hnr Hns Hth Hmb HV Hq HE HQ HP HF HRd HH HXo].

  Lemma cp_queued_in_upd : forall st r rs r0,
    cp_queued (upd_role st r rs) r0 =
    if Nat.eqb r0 r then rs_cp_pending rs ++ concat (rs_cp_queue rs) else cp_queued st r0.
  Proof. intros. unfold cp_queued. cbn. destruct (Nat.eqb r0 r); reflexivity. Qed.

  Ltac cp_X_tac HXo Hroles :=
    let r0 := fresh "r0" in
    split; [exact (proj1 HXo)
           | intros r0; rewrite Hroles;
             match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) end;
             cbn [set_role_vc cp_rs_issue cp_rs_commit cp_rs_wait rs_wgmma_queue
                  rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending];
             exact (proj2 HXo _)].

  Lemma cp_wait_fold_bars : forall L still r e (acc : epoch_state),
    es_bars (fold_left (cp_wait_f still r e) L acc) = es_bars acc.
  Proof.
    intros L still r e. induction L as [|s0 L IH]; intros acc; [reflexivity|].
    cbn [fold_left]. rewrite IH. unfold cp_wait_f.
    destruct (nat_in_list s0 still); [reflexivity|].
    destruct (sl_owner (es_slots acc s0)); try reflexivity.
    destruct (Nat.eqb _ r); reflexivity.
  Qed.

  Lemma cp_inv_read : forall stages n dec g pos V st r k r'',
    stages >= 3 -> r < 2 -> r'' < 2 -> g = S k ->
    cp_seg_inv stages n dec g pos V st ->
    cp_qp stages n dec r g (S (pos r)) = cp_qp stages n dec r g (pos r) ->
    (forall k', g = S (S k') -> dec k' = true -> S (pos r) <= 2 -> pos r <= 2) ->
    exists st', epoch_step st (ActGenericRead r (cp_own stages r'' k)) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r k r'' Hs Hr Hr'' Hg Hinv HR HHp.
    ci_destruct Hinv.
    set (X := cp_own stages r'' k).
    assert (HX : X < 2 * stages) by (apply cp_own_lt; lia).
    assert (HXr : cp_slot_role stages X = r'') by (apply cp_slot_role_own; lia).
    destruct (HRd k r'' Hg Hr'') as [Hnq Hvis]. fold X in Hnq, Hvis.
    assert (Hown : sl_owner (es_slots st X) = OwnerNone).
    { destruct (HQ X HX) as [_ H]. rewrite HXr in H. exact (H Hnq). }
    assert (Hset : cp_settled (es_slots st X))
      by (apply HP; [exact HX | rewrite HXr; exact Hnq | left; lia]).
    destruct Hset as [Hwr Hprox].
    assert (Hvis' : slot_has_visible_writer (cp_vc st r) (es_slots st X) = true)
      by (eapply slot_has_visible_writer_mono; [intros x; apply HV; exact Hr | exact Hvis]).
    set (vc' := vc_inc r (cp_vc st r)).
    set (sl1 := mk_slot_record (sl_writer (es_slots st X))
                  (epoch_pair_add r (vc' r) (sl_readers (es_slots st X)))
                  (sl_proxy (es_slots st X)) (sl_owner (es_slots st X))).
    set (st' := upd_slot (upd_role (set_unfenced st (unfenced_add r X (es_unfenced st))) r (set_role_vc (es_roles st r) vc')) X sl1).
    exists st'. split; [apply cp_step_read; [apply cp_lay; assumption|..]; lia || assumption|].
    assert (Hroles : forall r0, es_roles st' r0 =
              if Nat.eqb r0 r then set_role_vc (es_roles st r) vc' else es_roles st r0)
      by reflexivity.
    assert (Hslots : forall X0, es_slots st' X0 = if Nat.eqb X0 X then sl1 else es_slots st X0)
      by reflexivity.
    assert (Hvc : forall r0, cp_vc st' r0 = if Nat.eqb r0 r then vc' else cp_vc st r0).
    { intros r0. unfold cp_vc. rewrite Hroles. destruct (Nat.eqb r0 r); reflexivity. }
    assert (Hqd : forall r0, cp_queued st' r0 = cp_queued st r0).
    { intros r0. unfold st'. unfold cp_queued at 1. cbn [es_roles upd_slot upd_role set_unfenced].
      destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hgrow : forall w, cp_vc st w w <= cp_vc st' w w).
    { intros w. rewrite Hvc. destruct (Nat.eqb_spec w r) as [->|]; [apply vc_inc_le | lia]. }
    constructor; try assumption.
    - intros r0 x Hr0. rewrite Hvc. destruct (Nat.eqb_spec r0 r) as [->|]; [|apply HV; exact Hr0].
      pose proof (HV r x Hr). pose proof (vc_inc_le r (cp_vc st r) x). unfold vc'. lia.
    - intros r0 Hr0. rewrite Hroles. unfold cp_upd.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|apply Hq; exact Hr0].
      cbn [set_role_vc rs_cp_queue rs_cp_pending]. rewrite HR. apply Hq. exact Hr.
    - intros X0. rewrite Hslots. destruct (Nat.eqb_spec X0 X) as [->|].
      + destruct (HE X) as [HEw HEr]. split; cbn [sl1 sl_writer sl_readers].
        * intros w e Hw. destruct (HEw w e Hw). split; [assumption | specialize (Hgrow w); lia].
        * apply (epoch_pair_add_bound (fun w => cp_vc st' w w)); [exact Hr | rewrite Hvc, Nat.eqb_refl; lia |].
          intros w e Hin. destruct (HEr w e Hin). split; [assumption | specialize (Hgrow w); lia].
      + apply (cp_bounded_mono st); [exact Hgrow | apply HE].
    - intros X0 HX0. unfold cp_owner_ok. rewrite !Hqd, Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|]; [cbn [sl1 sl_owner]|]; apply HQ; assumption.
    - intros X0 HX0 Hnq0 _. rewrite Hqd in Hnq0. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|].
      + split; [exact Hwr | exact Hprox].
      + apply HP; [exact HX0 | exact Hnq0 | left; lia].
    - intros Hg0. lia.
    - intros k0 r1 Hg0 Hr1. rewrite Hqd, Hslots. destruct (HRd k0 r1 Hg0 Hr1) as [A B].
      split; [exact A|]. destruct (Nat.eqb_spec (cp_own stages r1 k0) X) as [E|]; [|exact B].
      rewrite E in B. exact B.
    - intros k0 r1 Hg0 Hr1 Hd Hp.
      assert (Hp0 : pos r1 <= 2).
      { unfold cp_upd in Hp. destruct (Nat.eqb_spec r1 r) as [->|]; [eapply HHp; eauto | exact Hp]. }
      destruct (HH k0 r1 Hg0 Hr1 Hd Hp0) as [A B]. rewrite Hqd, Hslots. split; [exact A|].
      replace (Nat.eqb (cp_own stages r1 (k0 + (stages - 1))) X) with false; [exact B|].
      symmetry. apply Nat.eqb_neq. intros E. unfold X in E.
      assert (k = S k0) by lia. subst k.
      exact (cp_read_ne_issue stages r1 r'' k0 Hs Hr1 Hr'' (eq_sym E)).
    - cp_X_tac HXo Hroles.
  Qed.

  Lemma cp_touched0_one : forall stages r X, cp_touched0 stages r 1 X -> X = cp_own stages r (stages - 1).
  Proof. intros stages r X [[H _]|[j [_ [_ H]]]]; [exact H | lia]. Qed.

  Lemma cp_qp_zero0 : forall stages n dec r, cp_qp stages n dec r 0 0 = ([], []).
  Proof. reflexivity. Qed.

  Lemma cp_inv_write : forall stages n dec g pos V st r,
    stages >= 3 -> r < 2 -> g = 0 -> pos r = 0 ->
    cp_seg_inv stages n dec g pos V st ->
    cp_qp stages n dec r g (S (pos r)) = cp_qp stages n dec r g (pos r) ->
    exists st', epoch_step st (ActGenericWrite r (cp_own stages r (stages - 1))) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r Hs Hr Hg Hp Hinv HR.
    ci_destruct Hinv. subst g.
    set (X := cp_own stages r (stages - 1)).
    assert (HX : X < 2 * stages) by (apply cp_own_lt; lia).
    assert (HXr : cp_slot_role stages X = r) by (apply cp_slot_role_own; lia).
    assert (Hemp : es_slots st X = empty_slot_record).
    { apply HF; [reflexivity | exact HX |]. rewrite HXr, Hp. apply cp_touched0_zero. }
    assert (Hq0 : cp_queued st r = []).
    { unfold cp_queued. pose proof (Hq r Hr) as E. rewrite Hp, cp_qp_zero0 in E.
      inversion E as [[E1 E2]]. rewrite E1, E2. reflexivity. }
    set (vc' := vc_inc r (cp_vc st r)).
    set (sl1 := mk_slot_record (Some (r, vc' r)) [] VisGeneric OwnerNone).
    set (st' := upd_slot (upd_role st r (set_role_vc (es_roles st r) vc')) X sl1).
    exists st'. split; [apply cp_step_write; [apply cp_lay; assumption|..]; lia || assumption|].
    assert (Hroles : forall r0, es_roles st' r0 =
              if Nat.eqb r0 r then set_role_vc (es_roles st r) vc' else es_roles st r0)
      by reflexivity.
    assert (Hslots : forall X0, es_slots st' X0 = if Nat.eqb X0 X then sl1 else es_slots st X0)
      by reflexivity.
    assert (Hvc : forall r0, cp_vc st' r0 = if Nat.eqb r0 r then vc' else cp_vc st r0).
    { intros r0. unfold cp_vc. rewrite Hroles. destruct (Nat.eqb r0 r); reflexivity. }
    assert (Hqd : forall r0, cp_queued st' r0 = cp_queued st r0).
    { intros r0. unfold st'. unfold cp_queued at 1. cbn [es_roles upd_slot upd_role set_unfenced].
      destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hgrow : forall w, cp_vc st w w <= cp_vc st' w w).
    { intros w. rewrite Hvc. destruct (Nat.eqb_spec w r) as [->|]; [apply vc_inc_le | lia]. }
    assert (Hpos : forall X0, X0 < 2 * stages -> cp_slot_role stages X0 <> r ->
              cp_upd pos r (cp_slot_role stages X0) = pos (cp_slot_role stages X0))
      by (intros; apply cp_upd_other; assumption).
    constructor; try assumption.
    - intros r0 x Hr0. rewrite Hvc. destruct (Nat.eqb_spec r0 r) as [->|]; [|apply HV; exact Hr0].
      pose proof (HV r x Hr). pose proof (vc_inc_le r (cp_vc st r) x). unfold vc'. lia.
    - intros r0 Hr0. rewrite Hroles. unfold cp_upd.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|apply Hq; exact Hr0].
      cbn [set_role_vc rs_cp_queue rs_cp_pending]. rewrite HR. apply Hq. exact Hr.
    - intros X0. rewrite Hslots. destruct (Nat.eqb_spec X0 X) as [->|].
      + split; cbn [sl1 sl_writer sl_readers].
        * intros w e Hw. injection Hw as <- <-. split; [exact Hr | rewrite Hvc, Nat.eqb_refl; lia].
        * intros w e [].
      + apply (cp_bounded_mono st); [exact Hgrow | apply HE].
    - intros X0 HX0. unfold cp_owner_ok. rewrite !Hqd, Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|]; [|apply HQ; assumption].
      rewrite HXr, Hq0. split; [intros [] | intros _; reflexivity].
    - intros X0 HX0 Hnq0 Hpre. rewrite Hqd in Hnq0. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + split; [eexists; reflexivity | reflexivity].
      + apply HP; [exact HX0 | exact Hnq0 |]. destruct Hpre as [Hpre|Hpre]; [lia|right].
        destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        * rewrite Ho, cp_upd_same, Hp in Hpre. apply cp_touched0_one in Hpre. contradiction.
        * rewrite (Hpos X0 HX0 Ho) in Hpre. exact Hpre.
    - intros _ X0 HX0 Hnt. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + exfalso. apply Hnt. rewrite HXr, cp_upd_same. left. split; [reflexivity | lia].
      + apply HF; [reflexivity | exact HX0 |].
        destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        * rewrite Ho, Hp. apply cp_touched0_zero.
        * rewrite (Hpos X0 HX0 Ho) in Hnt. exact Hnt.
    - intros k0 r1 Hg0. discriminate.
    - intros k0 r1 Hg0. discriminate.
    - cp_X_tac HXo Hroles.
  Qed.

  Lemma cp_inv_issue0 : forall stages n dec g pos V st r j,
    stages >= 3 -> r < 2 -> g = 0 -> j < stages - 1 -> pos r = 1 + 2 * j ->
    cp_seg_inv stages n dec g pos V st ->
    cp_qp stages n dec r g (S (pos r)) =
      cp_abs (cp_qp stages n dec r g (pos r)) (ActCpAsyncIssue r (cp_own stages r j)) ->
    exists st', epoch_step st (ActCpAsyncIssue r (cp_own stages r j)) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r j Hs Hr Hg Hj Hp Hinv HR.
    ci_destruct Hinv. subst g.
    set (X := cp_own stages r j).
    assert (HX : X < 2 * stages) by (apply cp_own_lt; lia).
    assert (HXr : cp_slot_role stages X = r) by (apply cp_slot_role_own; lia).
    assert (Hemp : es_slots st X = empty_slot_record).
    { apply HF; [reflexivity | exact HX |]. rewrite HXr, Hp. intros Ht.
      apply cp_touched0_own in Ht; lia. }
    set (sl1 := mk_slot_record (sl_writer (es_slots st X)) (sl_readers (es_slots st X))
                  VisNone (OwnerCpAsync r)).
    set (st' := upd_slot (upd_role st r (cp_rs_issue (es_roles st r) X)) X sl1).
    exists st'. split.
    { apply cp_step_issue; [apply cp_lay; assumption | lia | lia | rewrite Hemp; reflexivity]. }
    assert (Hroles : forall r0, es_roles st' r0 =
              if Nat.eqb r0 r then cp_rs_issue (es_roles st r) X else es_roles st r0)
      by reflexivity.
    assert (Hslots : forall X0, es_slots st' X0 = if Nat.eqb X0 X then sl1 else es_slots st X0)
      by reflexivity.
    assert (Hvc : forall r0, cp_vc st' r0 = cp_vc st r0).
    { intros r0. unfold cp_vc. rewrite Hroles. destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hqd : forall r0, cp_queued st' r0 =
              if Nat.eqb r0 r then X :: cp_queued st r else cp_queued st r0).
    { intros r0. unfold cp_queued. rewrite Hroles.
      destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hpos : forall X0, X0 < 2 * stages -> cp_slot_role stages X0 <> r ->
              cp_upd pos r (cp_slot_role stages X0) = pos (cp_slot_role stages X0))
      by (intros; apply cp_upd_other; assumption).
    assert (Hin_other : forall X0, X0 <> X ->
              In X0 (cp_queued st' (cp_slot_role stages X0)) <->
              In X0 (cp_queued st (cp_slot_role stages X0))).
    { intros X0 Hne. rewrite Hqd. destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [->|];
        [simpl; split; [intros [E|H]; [congruence | exact H] | intros H; right; exact H] | reflexivity]. }
    constructor; try assumption.
    - intros r0 x Hr0. rewrite Hvc. apply HV. exact Hr0.
    - intros r0 Hr0. rewrite Hroles. unfold cp_upd.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|apply Hq; exact Hr0].
      rewrite HR, <- (Hq r Hr). reflexivity.
    - intros X0. rewrite Hslots. apply (cp_bounded_mono st); [intros w; rewrite Hvc; lia|].
      destruct (Nat.eqb_spec X0 X) as [->|]; [|apply HE].
      destruct (HE X) as [A B]. split; exact A || exact B.
    - intros X0 HX0. unfold cp_owner_ok. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + rewrite HXr, Hqd, Nat.eqb_refl. split; [intros _; reflexivity | intros H; exfalso; apply H; left; reflexivity].
      + rewrite (Hin_other X0 Hne). apply HQ. exact HX0.
    - intros X0 HX0 Hnq0 Hpre. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + exfalso. apply Hnq0. rewrite HXr, Hqd, Nat.eqb_refl. left. reflexivity.
      + rewrite (Hin_other X0 Hne) in Hnq0. apply HP; [exact HX0 | exact Hnq0 |].
        destruct Hpre as [Hpre|Hpre]; [lia|right].
        destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        * rewrite Ho, cp_upd_same, Hp in Hpre. rewrite Ho, Hp.
          destruct Hpre as [[E1 E2]|[j' [Hj' [E1 E2]]]]; [left; split; [exact E1 | lia]|].
          right. exists j'. split; [exact Hj'|]. split; [exact E1|].
          destruct (Nat.eq_dec j' j) as [->|]; [contradiction | lia].
        * rewrite (Hpos X0 HX0 Ho) in Hpre. exact Hpre.
    - intros _ X0 HX0 Hnt. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + exfalso. apply Hnt. rewrite HXr, cp_upd_same, Hp. right. exists j. split; [exact Hj | split; [reflexivity | lia]].
      + apply HF; [reflexivity | exact HX0 |].
        destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        * rewrite Ho, cp_upd_same in Hnt. rewrite Ho. intros Ht. apply Hnt.
          eapply cp_touched0_mono; [|exact Ht]. lia.
        * rewrite (Hpos X0 HX0 Ho) in Hnt. exact Hnt.
    - intros k0 r1 Hg0. discriminate.
    - intros k0 r1 Hg0. discriminate.
    - cp_X_tac HXo Hroles.
  Qed.

  Lemma cp_inv_issueY : forall stages n dec g pos V st r k,
    stages >= 3 -> r < 2 -> g = S (S k) -> dec k = true -> pos r = 2 ->
    cp_seg_inv stages n dec g pos V st ->
    cp_qp stages n dec r g (S (pos r)) =
      cp_abs (cp_qp stages n dec r g (pos r))
        (ActCpAsyncIssue r (cp_own stages r (k + (stages - 1)))) ->
    exists st', epoch_step st (ActCpAsyncIssue r (cp_own stages r (k + (stages - 1)))) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r k Hs Hr Hg Hd Hp Hinv HR.
    ci_destruct Hinv.
    set (X := cp_own stages r (k + (stages - 1))).
    assert (HX : X < 2 * stages) by (apply cp_own_lt; lia).
    assert (HXr : cp_slot_role stages X = r) by (apply cp_slot_role_own; lia).
    destruct (HH k r Hg Hr Hd ltac:(lia)) as [Hnq [Hhw Hhr]]. fold X in Hnq, Hhw, Hhr.
    assert (Hown : sl_owner (es_slots st X) = OwnerNone).
    { destruct (HQ X HX) as [_ H]. rewrite HXr in H. exact (H Hnq). }
    set (sl1 := mk_slot_record (sl_writer (es_slots st X)) (sl_readers (es_slots st X))
                  VisNone (OwnerCpAsync r)).
    set (st' := upd_slot (upd_role st r (cp_rs_issue (es_roles st r) X)) X sl1).
    exists st'. split.
    { apply cp_step_issue; [apply cp_lay; assumption | lia | lia |]. unfold slot_writable_by. rewrite Hown.
      cbn [slot_owner_is_none andb].
      rewrite (slot_writer_hb_mono V (cp_vc st r)); [| intros x; apply HV; exact Hr | exact Hhw].
      rewrite (slot_readers_hb_mono V (cp_vc st r)); [reflexivity | intros x; apply HV; exact Hr | exact Hhr]. }
    assert (Hroles : forall r0, es_roles st' r0 =
              if Nat.eqb r0 r then cp_rs_issue (es_roles st r) X else es_roles st r0)
      by reflexivity.
    assert (Hslots : forall X0, es_slots st' X0 = if Nat.eqb X0 X then sl1 else es_slots st X0)
      by reflexivity.
    assert (Hvc : forall r0, cp_vc st' r0 = cp_vc st r0).
    { intros r0. unfold cp_vc. rewrite Hroles. destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hqd : forall r0, cp_queued st' r0 =
              if Nat.eqb r0 r then X :: cp_queued st r else cp_queued st r0).
    { intros r0. unfold cp_queued. rewrite Hroles.
      destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hin_other : forall X0 r0, X0 <> X ->
              In X0 (cp_queued st' r0) <-> In X0 (cp_queued st r0)).
    { intros X0 r0 Hne. rewrite Hqd. destruct (Nat.eqb_spec r0 r) as [->|];
        [simpl; split; [intros [E|H]; [congruence | exact H] | intros H; right; exact H] | reflexivity]. }
    assert (Hrd_ne : forall r', r' < 2 -> cp_own stages r' (S k) <> X).
    { intros r' Hr' E. exact (cp_read_ne_issue stages r r' k Hs Hr Hr' E). }
    constructor; try assumption.
    - intros r0 x Hr0. rewrite Hvc. apply HV. exact Hr0.
    - intros r0 Hr0. rewrite Hroles. unfold cp_upd.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|apply Hq; exact Hr0].
      rewrite HR, <- (Hq r Hr). reflexivity.
    - intros X0. rewrite Hslots. apply (cp_bounded_mono st); [intros w; rewrite Hvc; lia|].
      destruct (Nat.eqb_spec X0 X) as [->|]; [|apply HE].
      destruct (HE X) as [A B]. split; exact A || exact B.
    - intros X0 HX0. unfold cp_owner_ok. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + rewrite HXr, Hqd, Nat.eqb_refl. split; [intros _; reflexivity | intros H; exfalso; apply H; left; reflexivity].
      + rewrite (Hin_other X0 _ Hne). apply HQ. exact HX0.
    - intros X0 HX0 Hnq0 Hpre. rewrite Hslots.
      destruct (Nat.eqb_spec X0 X) as [->|Hne].
      + exfalso. apply Hnq0. rewrite HXr, Hqd, Nat.eqb_refl. left. reflexivity.
      + rewrite (Hin_other X0 _ Hne) in Hnq0. apply HP; [exact HX0 | exact Hnq0 | left; lia].
    - intros Hg0. lia.
    - intros k0 r1 Hg0 Hr1. assert (k0 = S k) by lia. subst k0.
      destruct (HRd (S k) r1 Hg0 Hr1) as [A B].
      rewrite (Hin_other _ _ (Hrd_ne r1 Hr1)), Hslots.
      replace (Nat.eqb (cp_own stages r1 (S k)) X) with false
        by (symmetry; apply Nat.eqb_neq; apply Hrd_ne; exact Hr1).
      split; assumption.
    - intros k0 r1 Hg0 Hr1 Hd1 Hp1. assert (k0 = k) by lia. subst k0.
      destruct (Nat.eqb_spec r1 r) as [->|Hne]; [rewrite cp_upd_same in Hp1; lia|].
      rewrite cp_upd_other in Hp1 by exact Hne.
      destruct (HH k r1 Hg Hr1 Hd1 Hp1) as [A B].
      assert (Hne' : cp_own stages r1 (k + (stages - 1)) <> X).
      { intros E. apply cp_own_inj in E; [lia | lia | exact Hr1 | exact Hr]. }
      rewrite (Hin_other _ _ Hne'), Hslots.
      replace (Nat.eqb (cp_own stages r1 (k + (stages - 1))) X) with false
        by (symmetry; apply Nat.eqb_neq; exact Hne').
      split; assumption.
    - cp_X_tac HXo Hroles.
  Qed.

  Lemma cp_inv_commit : forall stages n dec g pos V st r,
    stages >= 3 -> r < 2 ->
    cp_seg_inv stages n dec g pos V st ->
    cp_qp stages n dec r g (S (pos r)) = cp_abs (cp_qp stages n dec r g (pos r)) (ActCpAsyncCommit r) ->
    (g = 0 -> forall X, cp_touched0 stages r (S (pos r)) X -> cp_touched0 stages r (pos r) X) ->
    (forall k, g = S (S k) -> dec k = true -> 2 <= pos r) ->
    exists st', epoch_step st (ActCpAsyncCommit r) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r Hs Hr Hinv HR HT HHp.
    ci_destruct Hinv.
    set (st' := upd_role st r (cp_rs_commit (es_roles st r))).
    exists st'. split; [apply cp_step_commit; [apply cp_lay; assumption | lia]|].
    assert (Hroles : forall r0, es_roles st' r0 =
              if Nat.eqb r0 r then cp_rs_commit (es_roles st r) else es_roles st r0)
      by reflexivity.
    assert (Hslots : forall X0, es_slots st' X0 = es_slots st X0) by reflexivity.
    assert (Hvc : forall r0, cp_vc st' r0 = cp_vc st r0).
    { intros r0. unfold cp_vc. rewrite Hroles. destruct (Nat.eqb_spec r0 r) as [->|]; reflexivity. }
    assert (Hin : forall X0 r0, In X0 (cp_queued st' r0) <-> In X0 (cp_queued st r0)).
    { intros X0 r0. unfold cp_queued. rewrite Hroles.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|reflexivity].
      cbn [cp_rs_commit rs_cp_pending rs_cp_queue]. apply in_queued_commit. }
    assert (Hpos : forall X0, cp_slot_role stages X0 <> r ->
              cp_upd pos r (cp_slot_role stages X0) = pos (cp_slot_role stages X0))
      by (intros; apply cp_upd_other; assumption).
    constructor; try assumption.
    - intros r0 x Hr0. rewrite Hvc. apply HV. exact Hr0.
    - intros r0 Hr0. rewrite Hroles. unfold cp_upd.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|apply Hq; exact Hr0].
      rewrite HR, <- (Hq r Hr). reflexivity.
    - intros X0. rewrite Hslots. apply (cp_bounded_mono st); [intros w; rewrite Hvc; lia | apply HE].
    - intros X0 HX0. unfold cp_owner_ok. rewrite Hslots, Hin. apply HQ. exact HX0.
    - intros X0 HX0 Hnq0 Hpre. rewrite Hin in Hnq0. rewrite Hslots.
      apply HP; [exact HX0 | exact Hnq0 |]. destruct Hpre as [Hpre|Hpre]; [left; exact Hpre|].
      destruct (Nat.eq_dec g 0) as [Hg0|Hg0]; [|left; lia]. right.
      destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
      + rewrite Ho, cp_upd_same in Hpre. rewrite Ho. exact (HT Hg0 X0 Hpre).
      + rewrite (Hpos X0 Ho) in Hpre. exact Hpre.
    - intros Hg0 X0 HX0 Hnt. rewrite Hslots. apply HF; [exact Hg0 | exact HX0 |].
      destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
      + rewrite Ho, cp_upd_same in Hnt. rewrite Ho. intros Ht. apply Hnt.
        eapply cp_touched0_mono; [|exact Ht]. lia.
      + rewrite (Hpos X0 Ho) in Hnt. exact Hnt.
    - intros k0 r1 Hg0 Hr1. rewrite Hin, Hslots. apply HRd; assumption.
    - intros k0 r1 Hg0 Hr1 Hd1 Hp1.
      destruct (Nat.eqb_spec r1 r) as [->|Hne];
        [rewrite cp_upd_same in Hp1; specialize (HHp k0 Hg0 Hd1); lia|].
      rewrite cp_upd_other in Hp1 by exact Hne.
      rewrite Hin, Hslots. apply HH; assumption.
    - cp_X_tac HXo Hroles.
  Qed.

  Lemma cp_inv_wait : forall stages n dec g pos V st r keep,
    stages >= 3 -> r < 2 ->
    cp_seg_inv stages n dec g pos V st ->
    cp_qp stages n dec r g (S (pos r)) =
      cp_abs (cp_qp stages n dec r g (pos r)) (ActCpAsyncWait r keep) ->
    (g = 0 -> forall X, cp_touched0 stages r (S (pos r)) X -> cp_touched0 stages r (pos r) X) ->
    (forall k, g = S (S k) -> dec k = true -> 2 <= pos r) ->
    exists st', epoch_step st (ActCpAsyncWait r keep) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r keep Hs Hr Hinv HR HT HHp.
    ci_destruct Hinv.
    set (rs := es_roles st r).
    set (q := rs_cp_queue rs).
    set (m := length q - keep).
    set (still := rs_cp_pending rs ++ concat (skipn m q)).
    set (retired := concat (firstn m q)).
    set (vc' := vc_inc r (rs_vc rs)).
    set (acc := upd_role st r (cp_rs_wait r rs keep)).
    set (st' := fold_left (cp_wait_f still r (vc' r)) retired acc).
    exists st'. split; [apply cp_step_wait; [apply cp_lay; assumption | lia]|].
    destruct (cp_wait_fold retired still r (vc' r) acc) as [F1 [F2 [F3 [F4 [F5 F6]]]]].
    fold st' in F1, F2, F3, F4, F5, F6.
    assert (Hroles : forall r0, es_roles st' r0 =
              if Nat.eqb r0 r then cp_rs_wait r rs keep else es_roles st r0)
      by (intros r0; rewrite F4; reflexivity).
    set (cond := fun X0 => (nat_in_list X0 retired && negb (nat_in_list X0 still) &&
                            cp_owner_is r (sl_owner (es_slots st X0)))%bool).
    assert (Hslots : forall X0, es_slots st' X0 =
              if cond X0 then cp_retired_rec r (vc' r) else es_slots st X0)
      by (intros X0; rewrite F6; reflexivity).
    assert (Hvc : forall r0, cp_vc st' r0 = if Nat.eqb r0 r then vc' else cp_vc st r0).
    { intros r0. unfold cp_vc. rewrite Hroles. destruct (Nat.eqb r0 r); reflexivity. }
    assert (Hgrow : forall w, cp_vc st w w <= cp_vc st' w w).
    { intros w. rewrite Hvc. destruct (Nat.eqb_spec w r) as [->|]; [apply vc_inc_le | lia]. }
    assert (Hqr : cp_queued st' r = still).
    { unfold cp_queued. rewrite Hroles, Nat.eqb_refl. reflexivity. }
    assert (Hqo : forall r0, r0 <> r -> cp_queued st' r0 = cp_queued st r0).
    { intros r0 Hne. unfold cp_queued. rewrite Hroles.
      destruct (Nat.eqb_spec r0 r); [contradiction | reflexivity]. }
    assert (Hstill_sub : forall X0, In X0 still -> In X0 (cp_queued st r)).
    { intros X0 H. unfold still, cp_queued in *. apply in_app_or in H as [H|H];
        apply in_or_app; [left; exact H | right; eapply in_skipn_concat; exact H]. }
    assert (Hold_split : forall X0, In X0 (cp_queued st r) -> In X0 still \/ In X0 retired).
    { intros X0 H. unfold cp_queued in H. apply in_app_or in H as [H|H].
      - left. apply in_or_app. left. exact H.
      - destruct (in_concat_split X0 m q H) as [H'|H']; [right; exact H' | left; apply in_or_app; right; exact H']. }
    (* slots whose old owner is not [OwnerCpAsync r] are unchanged *)
    assert (Hkeep : forall X0, cp_owner_is r (sl_owner (es_slots st X0)) = false ->
              es_slots st' X0 = es_slots st X0).
    { intros X0 Ho. rewrite Hslots. unfold cond. rewrite Ho, andb_false_r. reflexivity. }
    assert (Hnot_r : forall X0, X0 < 2 * stages -> ~ In X0 (cp_queued st (cp_slot_role stages X0)) ->
              cp_owner_is r (sl_owner (es_slots st X0)) = false).
    { intros X0 HX0 Hn. destruct (HQ X0 HX0) as [_ H]. rewrite (H Hn). reflexivity. }
    assert (Hother : forall X0, X0 < 2 * stages -> cp_slot_role stages X0 <> r ->
              cp_owner_is r (sl_owner (es_slots st X0)) = false).
    { intros X0 HX0 Ho. destruct (HQ X0 HX0) as [H1 H2].
      destruct (in_dec Nat.eq_dec X0 (cp_queued st (cp_slot_role stages X0))) as [Hi|Hi].
      - rewrite (H1 Hi). simpl. apply Nat.eqb_neq. exact Ho.
      - rewrite (H2 Hi). reflexivity. }
    (* for own slots: leaving the queue means being retired *)
    assert (Hgone : forall X0, X0 < 2 * stages -> cp_slot_role stages X0 = r ->
              ~ In X0 still -> cond X0 = false -> ~ In X0 (cp_queued st r)).
    { intros X0 HX0 Ho Hnst Hc Hi. destruct (Hold_split X0 Hi) as [H|H]; [contradiction|].
      destruct (HQ X0 HX0) as [H1 _]. rewrite Ho in H1. specialize (H1 Hi).
      unfold cond in Hc. rewrite H1 in Hc. simpl in Hc. rewrite Nat.eqb_refl, andb_true_r in Hc.
      apply (proj2 (nat_in_list_false_iff X0 still)) in Hnst.
      rewrite Hnst, andb_true_r in Hc. unfold nat_in_list in Hc.
      assert (existsb (Nat.eqb X0) retired = true)
        by (apply existsb_exists; exists X0; split; [exact H | apply Nat.eqb_refl]).
      congruence. }
    assert (Hpos : forall X0, cp_slot_role stages X0 <> r ->
              cp_upd pos r (cp_slot_role stages X0) = pos (cp_slot_role stages X0))
      by (intros; apply cp_upd_other; assumption).
    constructor.
    - rewrite F1. exact Hnr.
    - rewrite F2. exact Hns.
    - rewrite F3. exact Hth.
    - intros m0. rewrite F5. exact (Hmb m0).
    - intros r0 x Hr0. rewrite Hvc. destruct (Nat.eqb_spec r0 r) as [->|]; [|apply HV; exact Hr0].
      pose proof (HV r x Hr). pose proof (vc_inc_le r (cp_vc st r) x). unfold vc', rs. unfold cp_vc in *. lia.
    - intros r0 Hr0. rewrite Hroles. unfold cp_upd.
      destruct (Nat.eqb_spec r0 r) as [->|]; [|apply Hq; exact Hr0].
      rewrite HR, <- (Hq r Hr). reflexivity.
    - intros X0. rewrite Hslots. destruct (cond X0).
      + split; cbn [cp_retired_rec sl_writer sl_readers].
        * intros w e Hw. injection Hw as <- <-. split; [exact Hr|].
          rewrite Hvc, Nat.eqb_refl. lia.
        * intros w e [].
      + apply (cp_bounded_mono st); [exact Hgrow | apply HE].
    - intros X0 HX0. unfold cp_owner_ok.
      destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
      + rewrite Ho, Hqr. split.
        * intros Hi. rewrite Hslots.
          assert (Hc : cond X0 = false).
          { assert (E : nat_in_list X0 still = true)
              by (apply existsb_exists; exists X0; split; [exact Hi | apply Nat.eqb_refl]).
            unfold cond. rewrite E. simpl. rewrite andb_false_r. reflexivity. }
          rewrite Hc. destruct (HQ X0 HX0) as [H1 _]. rewrite Ho in H1. apply H1.
          apply Hstill_sub. exact Hi.
        * intros Hn. rewrite Hslots. destruct (cond X0) eqn:Hc; [reflexivity|].
          destruct (HQ X0 HX0) as [_ H2]. rewrite Ho in H2. apply H2.
          exact (Hgone X0 HX0 Ho Hn Hc).
      + rewrite (Hqo _ Ho), (Hkeep X0 (Hother X0 HX0 Ho)). apply HQ. exact HX0.
    - intros X0 HX0 Hnq0 Hpre.
      assert (Hpre' : 1 <= g \/ cp_touched0 stages (cp_slot_role stages X0)
                                 (pos (cp_slot_role stages X0)) X0).
      { destruct Hpre as [Hpre|Hpre]; [left; exact Hpre|].
        destruct (Nat.eq_dec g 0) as [Hg0|Hg0]; [|left; lia]. right.
        destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        - rewrite Ho, cp_upd_same in Hpre. rewrite Ho. exact (HT Hg0 X0 Hpre).
        - rewrite (Hpos X0 Ho) in Hpre. exact Hpre. }
      rewrite Hslots. destruct (cond X0) eqn:Hc.
      + split; [eexists; reflexivity | reflexivity].
      + apply HP; [exact HX0 | | exact Hpre'].
        destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        * rewrite Ho in Hnq0 |- *. rewrite Hqr in Hnq0. exact (Hgone X0 HX0 Ho Hnq0 Hc).
        * rewrite (Hqo _ Ho) in Hnq0. exact Hnq0.
    - intros Hg0 X0 HX0 Hnt.
      assert (Hnt' : ~ cp_touched0 stages (cp_slot_role stages X0) (pos (cp_slot_role stages X0)) X0).
      { destruct (Nat.eqb_spec (cp_slot_role stages X0) r) as [Ho|Ho].
        - rewrite Ho, cp_upd_same in Hnt. rewrite Ho. intros Ht. apply Hnt.
          eapply cp_touched0_mono; [|exact Ht]. lia.
        - rewrite (Hpos X0 Ho) in Hnt. exact Hnt. }
      pose proof (HF Hg0 X0 HX0 Hnt') as He.
      rewrite Hkeep; [exact He | rewrite He; reflexivity].
    - intros k0 r1 Hg0 Hr1. destruct (HRd k0 r1 Hg0 Hr1) as [A B].
      assert (HY : cp_own stages r1 k0 < 2 * stages) by (apply cp_own_lt; lia).
      assert (HYr : cp_slot_role stages (cp_own stages r1 k0) = r1) by (apply cp_slot_role_own; lia).
      assert (Hk : cp_owner_is r (sl_owner (es_slots st (cp_own stages r1 k0))) = false)
        by (apply Hnot_r; [exact HY | rewrite HYr; exact A]).
      rewrite (Hkeep _ Hk). split; [|exact B].
      destruct (Nat.eqb_spec r1 r) as [->|Hne].
      + rewrite Hqr. intros Hi. apply A. apply Hstill_sub. exact Hi.
      + rewrite (Hqo _ Hne). exact A.
    - intros k0 r1 Hg0 Hr1 Hd1 Hp1.
      destruct (Nat.eqb_spec r1 r) as [->|Hne];
        [rewrite cp_upd_same in Hp1; specialize (HHp k0 Hg0 Hd1); lia|].
      rewrite cp_upd_other in Hp1 by exact Hne.
      destruct (HH k0 r1 Hg0 Hr1 Hd1 Hp1) as [A B].
      assert (HY : cp_own stages r1 (k0 + (stages - 1)) < 2 * stages) by (apply cp_own_lt; lia).
      assert (HYr : cp_slot_role stages (cp_own stages r1 (k0 + (stages - 1))) = r1)
        by (apply cp_slot_role_own; lia).
      rewrite (Hqo _ Hne), (Hkeep _ (Hnot_r _ HY ltac:(rewrite HYr; exact A))).
      split; assumption.
    - split.
      + pose proof (cp_wait_fold_bars retired still r (vc' r) acc) as Eb. fold st' in Eb.
        unfold cp_bar0. rewrite Eb. exact (proj1 HXo).
      + intros r0. rewrite Hroles. destruct (Nat.eqb r0 r);
          [cbn [cp_rs_wait rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs
                rs_bulk_queue rs_bulk_pending]; exact (proj2 HXo r) | exact (proj2 HXo r0)].
  Qed.

  Lemma cp_slot_role_lt : forall stages X, cp_slot_role stages X < 2.
  Proof. intros. unfold cp_slot_role, RoleT0, RoleT1. destruct (_ <? _); lia. Qed.

  Lemma cp_touched0_full : forall stages X, stages >= 1 -> X < 2 * stages ->
    cp_touched0 stages (cp_slot_role stages X) (2 * stages) X.
  Proof.
    intros stages X Hs HX. unfold cp_touched0, cp_own, cp_slot_role, RoleT0, RoleT1.
    destruct (X <? stages) eqn:E; [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E].
    - destruct (Nat.eq_dec X (stages - 1)) as [->|Hne].
      + left. rewrite Nat.mod_small by lia. split; lia.
      + right. exists X. rewrite Nat.mod_small by lia. repeat split; lia.
    - destruct (Nat.eq_dec X (2 * stages - 1)) as [Heq|Hne].
      + left. rewrite Nat.mod_small by lia. split; lia.
      + right. exists (X - stages). rewrite Nat.mod_small by lia. repeat split; lia.
  Qed.

  Lemma cp_bounded_hb : forall st V sl,
    (forall w, w < 2 -> cp_vc st w w <= V w) -> cp_bounded st sl -> cp_hb V sl.
  Proof.
    intros st V sl Hle [Hw Hr]. split.
    - unfold slot_writer_happens_before. destruct (sl_writer sl) as [[w e]|] eqn:E; [|reflexivity].
      destruct (Hw w e eq_refl) as [Hw2 He]. unfold vc_happens_after. apply Nat.leb_le.
      specialize (Hle w Hw2). lia.
    - unfold slot_readers_happen_before. apply forallb_forall. intros [w e] Hin.
      destruct (Hr w e Hin) as [Hw2 He]. unfold vc_happens_after. apply Nat.leb_le.
      specialize (Hle w Hw2). lia.
  Qed.

  Lemma cp_bounded_visible : forall st V sl,
    (forall w, w < 2 -> cp_vc st w w <= V w) -> cp_bounded st sl -> cp_settled sl ->
    slot_has_visible_writer V sl = true.
  Proof.
    intros st V sl Hle [Hw _] [[[w e] E] _]. unfold slot_has_visible_writer. rewrite E.
    destruct (Hw w e E) as [Hw2 He]. unfold vc_happens_after. apply Nat.leb_le.
    specialize (Hle w Hw2). lia.
  Qed.

  Lemma cp_bar_wf : forall st, es_n_roles st = 2 -> es_role_threads st = cp_async_threads ->
    act_wf st cp_bar = true.
  Proof.
    intros st Hnr Hth. unfold act_wf, roles_layout_ok, cp_bar. rewrite Hnr, Hth.
    cbn [act_shape_ok]. unfold role_ok, role_threads_sum. rewrite Hnr, Hth. reflexivity.
  Qed.

  Lemma cp_inv_bar : forall stages n dec g pos V st,
    stages >= 3 -> g <= S n ->
    pos RoleT0 = length (cp_seg stages n dec RoleT0 g) ->
    pos RoleT1 = length (cp_seg stages n dec RoleT1 g) ->
    cp_seg_inv stages n dec g pos V st ->
    exists st', epoch_step st cp_bar = Some st' /\ (forall m, es_mbars st' m = None) /\
      (g <= n -> cp_seg_inv stages n dec (S g) (fun _ => 0) (cp_vc st' RoleT0) st').
  Proof.
    intros stages n dec g pos V st Hs Hg Hp0 Hp1 Hinv.
    ci_destruct Hinv.
    destruct (cp_bar_step_some st Hnr Hth (proj1 HXo)) as [st' [Hb HbB]].
    replace (role_threads_sum st [RoleT0; RoleT1]) with 128 in Hb
      by (unfold role_threads_sum; cbn [fold_right]; rewrite Hth; reflexivity).
    fold cp_bar in Hb.
    exists st'.
    destruct (bar_sync_2_spec st 0 RoleT0 RoleT1 128 st' ltac:(discriminate) Hb)
      as [B1 [B2 [B3 [B4 [B5 [B6 [B7 [B8 [B9 B10]]]]]]]]].
    split; [exact Hb|]. split; [intros m; rewrite B5; apply Hmb|].
    intros Hgn.
    set (V' := cp_vc st' RoleT0).
    assert (HV'r : forall r, r < 2 -> cp_vc st' r = V').
    { intros [|[|r]] Hr; [reflexivity | symmetry; exact B6 | lia]. }
    assert (Hge : forall r x, r < 2 -> cp_vc st r x <= V' x).
    { intros r x Hr. unfold V', cp_vc. rewrite B7. unfold vc_join.
      pose proof (vc_inc_le RoleT0 (rs_vc (es_roles st RoleT0)) x).
      pose proof (vc_inc_le RoleT1 (rs_vc (es_roles st RoleT1)) x).
      destruct r as [|[|]]; [unfold RoleT0 in *; lia | unfold RoleT1 in *; lia | lia]. }
    assert (Hge' : forall w, w < 2 -> cp_vc st w w <= V' w) by (intros; apply Hge; assumption).
    assert (Hrq : forall r, r < 2 ->
              rs_cp_queue (es_roles st' r) = rs_cp_queue (es_roles st r) /\
              rs_cp_pending (es_roles st' r) = rs_cp_pending (es_roles st r)).
    { intros [|[|r]] Hr; [change 0 with RoleT0; rewrite B8 | change 1 with RoleT1; rewrite B9 | lia];
        cbn [set_role_vc rs_cp_queue rs_cp_pending]; split; reflexivity. }
    assert (Hqd : forall r, r < 2 -> cp_queued st' r = cp_queued st r).
    { intros r Hr. unfold cp_queued. destruct (Hrq r Hr) as [-> ->]. reflexivity. }
    assert (Hqend : forall r, r < 2 ->
              (rs_cp_queue (es_roles st r), rs_cp_pending (es_roles st r)) =
              (cp_qstart stages dec r (S g), [])).
    { intros r Hr. rewrite (Hq r Hr). unfold cp_qp.
      assert (Hpr : pos r = length (cp_seg stages n dec r g))
        by (destruct r as [|[|]]; [exact Hp0 | exact Hp1 | lia]).
      rewrite Hpr, firstn_all. apply cp_seg_end; lia. }
    assert (Hqst : forall r, r < 2 -> cp_queued st r = concat (cp_qstart stages dec r (S g))).
    { intros r Hr. unfold cp_queued. injection (Hqend r Hr) as -> ->. reflexivity. }
    assert (Hsettled : forall X, X < 2 * stages ->
              ~ In X (cp_queued st (cp_slot_role stages X)) -> cp_settled (es_slots st X)).
    { intros X HX Hn. apply HP; [exact HX | exact Hn |].
      destruct g as [|g']; [right | left; lia].
      assert (Hpr : pos (cp_slot_role stages X) = 2 * stages).
      { pose proof (cp_slot_role_lt stages X) as Hl.
        destruct (cp_slot_role stages X) as [|[|]];
          [rewrite (length_cp_seg0 stages n dec RoleT0) in Hp0 by lia; exact Hp0
          |rewrite (length_cp_seg0 stages n dec RoleT1) in Hp1 by lia; exact Hp1 | lia]. }
      rewrite Hpr. apply cp_touched0_full; lia. }
    constructor.
    - rewrite B1. exact Hnr.
    - rewrite B2. exact Hns.
    - rewrite B3. exact Hth.
    - intros m. rewrite B5. apply Hmb.
    - intros r x Hr. rewrite (HV'r r Hr). lia.
    - intros r Hr. unfold cp_qp. cbn [firstn fold_left].
      destruct (Hrq r Hr) as [-> ->]. exact (Hqend r Hr).
    - intros X. rewrite B4. apply (cp_bounded_mono st); [|apply HE].
      intros [|[|w]]; [rewrite (HV'r 0) by lia; apply Hge; lia | rewrite (HV'r 1) by lia; apply Hge; lia |].
      unfold cp_vc. rewrite B10 by (unfold RoleT0, RoleT1; lia). lia.
    - intros X HX. unfold cp_owner_ok. rewrite B4, (Hqd _ (cp_slot_role_lt stages X)).
      apply HQ. exact HX.
    - intros X HX Hn _. rewrite B4. rewrite (Hqd _ (cp_slot_role_lt stages X)) in Hn.
      apply Hsettled; assumption.
    - intros H. discriminate.
    - intros k r' Hk Hr'. injection Hk as <-.
      assert (HY : cp_own stages r' g < 2 * stages) by (apply cp_own_lt; lia).
      assert (Hnq : ~ In (cp_own stages r' g) (cp_queued st r'))
        by (rewrite (Hqst r' Hr'); apply cp_qstart_read_free; lia).
      rewrite (Hqd r' Hr'), B4. split; [exact Hnq|].
      apply (cp_bounded_visible st); [exact Hge' | apply HE |].
      apply Hsettled; [exact HY | rewrite cp_slot_role_own by lia; exact Hnq].
    - intros k r1 Hk Hr1 _ _. injection Hk as Hk. subst g.
      rewrite (Hqd r1 Hr1), B4. split.
      + rewrite (Hqst r1 Hr1). apply cp_qstart_issue_free; lia.
      + apply (cp_bounded_hb st); [exact Hge' | apply HE].
    - split; [right; exact HbB|].
      intros [|[|r0]]; [change 0 with RoleT0; rewrite B8 | change 1 with RoleT1; rewrite B9
                       | rewrite B10 by (unfold RoleT0, RoleT1; lia)];
        cbn [set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs
             rs_bulk_queue rs_bulk_pending]; apply (proj2 HXo).
  Qed.

  (** The last segment ends with [cp.async.wait_group 0]: both queues drain. *)
  Lemma cp_seg_last_drained : forall stages n dec r,
    fold_left cp_abs (cp_seg stages n dec r (S n)) (cp_qstart stages dec r (S n), []) = ([], []).
  Proof.
    intros stages n dec r. unfold cp_seg, cp_wk. rewrite Nat.eqb_refl, fold_left_app.
    cbn [fold_left cp_abs].
    assert (Hp : snd (fold_left cp_abs (cp_open stages dec r n)
                        (cp_qstart stages dec r (S n), [])) = []).
    { destruct n as [|k]; unfold cp_open, cp_rd; [reflexivity|].
      rewrite fold_left_app. unfold cp_mid. destruct (dec k); reflexivity. }
    destruct (fold_left cp_abs (cp_open stages dec r n) (cp_qstart stages dec r (S n), []))
      as [q pd] eqn:E.
    cbn [fst snd] in *. subst pd. rewrite Nat.sub_0_r, skipn_all. reflexivity.
  Qed.

  Lemma cp_inv_bar_drained : forall stages n dec pos V st st',
    pos RoleT0 = length (cp_seg stages n dec RoleT0 (S n)) ->
    pos RoleT1 = length (cp_seg stages n dec RoleT1 (S n)) ->
    cp_seg_inv stages n dec (S n) pos V st ->
    epoch_step st cp_bar = Some st' ->
    roles_drained st'.
  Proof.
    intros stages n dec pos V st st' Hp0 Hp1 Hinv Hb.
    ci_destruct Hinv.
    destruct (bar_sync_2_spec st 0 RoleT0 RoleT1 128 st' ltac:(discriminate) Hb)
      as [B1 [_ [_ [_ [_ [_ [_ [B8 [B9 _]]]]]]]]].
    intros r Hr. rewrite B1, Hnr in Hr.
    assert (Hd : forall r, r < 2 -> rs_cp_queue (es_roles st r) = [] /\ rs_cp_pending (es_roles st r) = []).
    { intros r0 Hr0. pose proof (Hq r0 Hr0) as E. unfold cp_qp in E.
      assert (Hpr : pos r0 = length (cp_seg stages n dec r0 (S n)))
        by (destruct r0 as [|[|]]; [exact Hp0 | exact Hp1 | lia]).
      rewrite Hpr, firstn_all, cp_seg_last_drained in E. injection E as -> ->. split; reflexivity. }
    destruct r as [|[|r]]; [change 0 with RoleT0; rewrite B8 | change 1 with RoleT1; rewrite B9 | lia];
      unfold role_drained; cbn [set_role_vc rs_cp_queue rs_cp_pending rs_wgmma_queue
        rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending];
      [destruct (Hd 0 ltac:(lia)) as [D1 D2] | destruct (Hd 1 ltac:(lia)) as [D1 D2]];
      [destruct (proj2 HXo 0) as [W1 [W2 [W3 [W4 W5]]]] | destruct (proj2 HXo 1) as [W1 [W2 [W3 [W4 W5]]]]];
      repeat split; assumption.
  Qed.

End CpAsyncConcurrentSteps.

Section CpAsyncConcurrentLocal.

  Lemma cp_nth_fill : forall stages r j d, j < stages - 1 ->
    nth (2 * j) (cp_fill stages r) d = ActCpAsyncIssue r (cp_own stages r j) /\
    nth (S (2 * j)) (cp_fill stages r) d = ActCpAsyncCommit r.
  Proof.
    intros stages r j d Hj. unfold cp_fill.
    assert (H : forall m a j, j < m ->
      nth (2 * j) (flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r])
                     (seq a m)) d = ActCpAsyncIssue r (cp_own stages r (a + j)) /\
      nth (S (2 * j)) (flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r])
                     (seq a m)) d = ActCpAsyncCommit r).
    { induction m as [|m IH]; intros a j0 Hj0; [lia|]. cbn [seq flat_map app].
      destruct j0 as [|j0].
      - rewrite Nat.add_0_r. split; reflexivity.
      - replace (2 * S j0) with (S (S (2 * j0))) by lia. cbn [nth].
        replace (a + S j0) with (S a + j0) by lia. apply IH. lia. }
    exact (H (stages - 1) 0 j Hj).
  Qed.

  Lemma cp_seg_local : forall stages n dec r g a,
    In a (cp_seg stages n dec r g) -> is_local_action a = true.
  Proof.
    intros stages n dec r g a Hin. destruct g as [|[|k]]; unfold cp_seg, cp_open, cp_rd, cp_mid in Hin.
    - apply in_app_or in Hin as [Hin|Hin]; [destruct Hin as [<-|[]]; reflexivity|].
      apply in_app_or in Hin as [Hin|Hin]; [|destruct Hin as [<-|[]]; reflexivity].
      unfold cp_fill in Hin. apply in_flat_map in Hin as [j [_ Hj]].
      destruct Hj as [<-|[<-|[]]]; reflexivity.
    - destruct Hin as [<-|[<-|[<-|[]]]]; reflexivity.
    - repeat (apply in_app_or in Hin as [Hin|Hin]);
        try (destruct (dec k)); repeat (destruct Hin as [<-|Hin]; [reflexivity|]); destruct Hin.
  Qed.

  Lemma cp_local_step : forall stages n dec g pos V st r,
    stages >= 3 -> r < 2 ->
    pos r < length (cp_seg stages n dec r g) ->
    cp_seg_inv stages n dec g pos V st ->
    exists st', epoch_step st (nth (pos r) (cp_seg stages n dec r g) cp_bar) = Some st' /\
      cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r Hs Hr Hlt Hinv.
    pose proof (cp_qp_S stages n dec r g (pos r) Hlt) as HR0.
    destruct g as [|[|k]].
    - rewrite length_cp_seg0 in Hlt by lia.
      destruct (Nat.eq_dec (pos r) 0) as [Hp|Hp0].
      { assert (Ha : nth (pos r) (cp_seg stages n dec r 0) cp_bar =
                     ActGenericWrite r (cp_own stages r (stages - 1))) by (rewrite Hp; reflexivity).
        rewrite Ha in HR0 |- *. cbn [cp_abs] in HR0.
        apply cp_inv_write; assumption || reflexivity. }
      destruct (Nat.eq_dec (pos r) (2 * stages - 1)) as [Hp|Hpw].
      { assert (Ha : nth (pos r) (cp_seg stages n dec r 0) cp_bar = ActCpAsyncWait r (stages - 2)).
        { rewrite Hp. unfold cp_seg. cbn [app].
          replace (2 * stages - 1) with (S (length (cp_fill stages r) + 0))
            by (rewrite length_cp_fill; lia).
          cbn [nth]. rewrite app_nth2_plus. reflexivity. }
        rewrite Ha in HR0 |- *.
        apply cp_inv_wait; try assumption.
        - intros _ X. rewrite Hp. replace (S (2 * stages - 1)) with (2 * stages) by lia.
          intros [[A B]|[j [C [D E]]]]; [left; split; [exact A | lia] | right; exists j; repeat split; [exact C | exact D | lia]].
        - intros k0 Hk0. discriminate. }
      destruct (Nat.Even_or_Odd (pos r - 1)) as [[j Hj]|[j Hj]].
      + assert (Hp : pos r = S (2 * j)) by lia.
        assert (Hjl : j < stages - 1) by lia.
        assert (Ha : nth (pos r) (cp_seg stages n dec r 0) cp_bar = ActCpAsyncIssue r (cp_own stages r j)).
        { rewrite Hp. unfold cp_seg. cbn [app nth].
          rewrite app_nth1 by (rewrite length_cp_fill; lia).
          apply (cp_nth_fill stages r j cp_bar Hjl). }
        rewrite Ha in HR0 |- *.
        apply (cp_inv_issue0 stages n dec 0 pos V st r j); try assumption; try reflexivity; lia.
      + assert (Hp : pos r = S (S (2 * j))) by lia.
        assert (Hjl : j < stages - 1) by lia.
        assert (Ha : nth (pos r) (cp_seg stages n dec r 0) cp_bar = ActCpAsyncCommit r).
        { rewrite Hp. unfold cp_seg. cbn [app nth].
          rewrite app_nth1 by (rewrite length_cp_fill; lia).
          apply (cp_nth_fill stages r j cp_bar Hjl). }
        rewrite Ha in HR0 |- *.
        apply cp_inv_commit; try assumption.
        * intros _ X. rewrite Hp.
          intros [[A B]|[j' [C [D E]]]]; [left; split; [exact A | lia] | right; exists j'; repeat split; [exact C | exact D | lia]].
        * intros k0 Hk0. discriminate.
    - unfold cp_seg, cp_open, cp_rd in Hlt. cbn [length app] in Hlt.
      assert (Hc : pos r = 0 \/ pos r = 1 \/ pos r = 2) by lia.
      destruct Hc as [Hp|[Hp|Hp]].
      + assert (Ha : nth (pos r) (cp_seg stages n dec r 1) cp_bar = ActGenericRead r (cp_own stages 0 0))
          by (rewrite Hp; reflexivity).
        rewrite Ha in HR0 |- *. cbn [cp_abs] in HR0.
        apply (cp_inv_read stages n dec 1 pos V st r 0 0); try assumption; try lia; try reflexivity.
        all: intros; lia.
      + assert (Ha : nth (pos r) (cp_seg stages n dec r 1) cp_bar = ActGenericRead r (cp_own stages 1 0))
          by (rewrite Hp; reflexivity).
        rewrite Ha in HR0 |- *. cbn [cp_abs] in HR0.
        apply (cp_inv_read stages n dec 1 pos V st r 0 1); try assumption; try lia; try reflexivity.
        all: intros; lia.
      + assert (Ha : nth (pos r) (cp_seg stages n dec r 1) cp_bar = ActCpAsyncWait r (cp_wk stages n 0))
          by (rewrite Hp; reflexivity).
        rewrite Ha in HR0 |- *.
        apply cp_inv_wait; try assumption; [intros H; discriminate | intros k0 Hk0; lia].
    - assert (Hrd : forall r'', r'' < 2 ->
                nth (pos r) (cp_seg stages n dec r (S (S k))) cp_bar = ActGenericRead r (cp_own stages r'' (S k)) ->
                exists st', epoch_step st (nth (pos r) (cp_seg stages n dec r (S (S k))) cp_bar) = Some st' /\
                  cp_seg_inv stages n dec (S (S k)) (cp_upd pos r) V st').
      { intros r'' Hr'' Ha. rewrite Ha in HR0 |- *. cbn [cp_abs] in HR0.
        apply (cp_inv_read stages n dec (S (S k)) pos V st r (S k) r''); try assumption; try lia;
          try reflexivity; intros; lia. }
      assert (Hcw : forall a, (a = ActCpAsyncCommit r \/ exists kp, a = ActCpAsyncWait r kp) ->
                2 <= pos r ->
                nth (pos r) (cp_seg stages n dec r (S (S k))) cp_bar = a ->
                exists st', epoch_step st (nth (pos r) (cp_seg stages n dec r (S (S k))) cp_bar) = Some st' /\
                  cp_seg_inv stages n dec (S (S k)) (cp_upd pos r) V st').
      { intros a [->|[kp ->]] H2 Ha; rewrite Ha in HR0 |- *.
        - apply cp_inv_commit; try assumption; [intros H; discriminate | intros; lia].
        - apply cp_inv_wait; try assumption; [intros H; discriminate | intros; lia]. }
      assert (Hnth : forall q, nth q (cp_seg stages n dec r (S (S k))) cp_bar =
                nth q ([ActGenericRead r (cp_own stages 0 (S k)); ActGenericRead r (cp_own stages 1 (S k))] ++
                       (if dec k then [ActCpAsyncIssue r (cp_own stages r (k + (stages - 1)))] else []) ++
                       [ActCpAsyncCommit r; ActCpAsyncWait r (cp_wk stages n (S k))]) cp_bar).
      { intros q. unfold cp_seg, cp_open, cp_rd, cp_mid. replace (k + 1) with (S k) by lia.
        rewrite <- !app_assoc. reflexivity. }
      assert (Hlen : length (cp_seg stages n dec r (S (S k))) = if dec k then 5 else 4).
      { unfold cp_seg, cp_open, cp_rd, cp_mid. rewrite !length_app. destruct (dec k); reflexivity. }
      rewrite Hlen in Hlt.
      destruct (dec k) eqn:Hd.
      + assert (Hc : pos r = 0 \/ pos r = 1 \/ pos r = 2 \/ pos r = 3 \/ pos r = 4) by lia.
        destruct Hc as [Hp|[Hp|[Hp|[Hp|Hp]]]].
        * apply (Hrd 0); [lia | rewrite Hnth, Hp; reflexivity].
        * apply (Hrd 1); [lia | rewrite Hnth, Hp; reflexivity].
        * assert (Ha : nth (pos r) (cp_seg stages n dec r (S (S k))) cp_bar =
                     ActCpAsyncIssue r (cp_own stages r (k + (stages - 1)))) by (rewrite Hnth, Hp; reflexivity).
          rewrite Ha in HR0 |- *.
          apply (cp_inv_issueY stages n dec (S (S k)) pos V st r k); try assumption; try reflexivity.
        * apply (Hcw _ (or_introl eq_refl)); [lia | rewrite Hnth, Hp; reflexivity].
        * apply (Hcw (ActCpAsyncWait r (cp_wk stages n (S k))) (or_intror (ex_intro _ _ eq_refl))); [lia | rewrite Hnth, Hp; reflexivity].
      + assert (Hc : pos r = 0 \/ pos r = 1 \/ pos r = 2 \/ pos r = 3) by lia.
        destruct Hc as [Hp|[Hp|[Hp|Hp]]].
        * apply (Hrd 0); [lia | rewrite Hnth, Hp; reflexivity].
        * apply (Hrd 1); [lia | rewrite Hnth, Hp; reflexivity].
        * apply (Hcw _ (or_introl eq_refl)); [lia | rewrite Hnth, Hp; reflexivity].
        * apply (Hcw (ActCpAsyncWait r (cp_wk stages n (S k))) (or_intror (ex_intro _ _ eq_refl))); [lia | rewrite Hnth, Hp; reflexivity].
  Qed.

End CpAsyncConcurrentLocal.

Section CpAsyncConcurrentMain.

  (** *** The concurrent invariant

      Either both roles are inside segment [g] at positions [pos], with
      [cp_seg_inv] holding, or both programs are finished (after the drain
      barrier) and no mbarrier exists.  The ranking function is the total
      number of remaining actions. *)
  Definition cp_conc_inv (stages n : nat) (dec : nat -> bool) (st : epoch_state) (pcs : role_pcs)
    : Prop :=
    (exists g pos V, g <= S n /\
       pos RoleT0 <= length (cp_seg stages n dec RoleT0 g) /\
       pos RoleT1 <= length (cp_seg stages n dec RoleT1 g) /\
       pcs = [(RoleT0, cp_rest stages n dec RoleT0 g (pos RoleT0));
              (RoleT1, cp_rest stages n dec RoleT1 g (pos RoleT1))] /\
       cp_seg_inv stages n dec g pos V st) \/
    (pcs = [(RoleT0, []); (RoleT1, [])] /\ (forall m, es_mbars st m = None) /\ roles_drained st).

  Definition cp_mu (st : epoch_state) (pcs : role_pcs) : nat :=
    fold_right (fun p acc => length (snd p) + acc) 0 pcs.

  Lemma cp_lookup2 : forall r (A B X : list epoch_action),
    lookup_pc r [(RoleT0, A); (RoleT1, B)] = Some X ->
    (r = RoleT0 /\ X = A) \/ (r = RoleT1 /\ X = B).
  Proof.
    intros [|[|r]] A B X H; cbn in H; inversion H; subst; [left | right]; split; reflexivity.
  Qed.

  Lemma cp_rest_head : forall stages n dec r g p, p < length (cp_seg stages n dec r g) ->
    cp_rest stages n dec r g p =
    nth p (cp_seg stages n dec r g) cp_bar :: cp_rest stages n dec r g (S p).
  Proof.
    intros. unfold cp_rest. rewrite (skipn_S_nth _ _ p cp_bar) by assumption. reflexivity.
  Qed.

  Lemma cp_rest_end : forall stages n dec r g,
    cp_rest stages n dec r g (length (cp_seg stages n dec r g)) =
    cp_bar :: cp_segs_from stages n dec r (S g).
  Proof. intros. unfold cp_rest. rewrite skipn_all. reflexivity. Qed.

  Lemma cp_segs_from_rest : forall stages n dec r g, g <= S n ->
    cp_segs_from stages n dec r g = cp_rest stages n dec r g 0.
  Proof. intros. rewrite cp_segs_from_cons by assumption. reflexivity. Qed.

  (** A role's next action is local iff it is still inside its segment. *)
  Lemma cp_active_local : forall stages n dec g pos V st r act rest,
    stages >= 3 -> r < 2 -> pos r <= length (cp_seg stages n dec r g) ->
    cp_rest stages n dec r g (pos r) = act :: rest -> is_local_action act = true ->
    cp_seg_inv stages n dec g pos V st ->
    pos r < length (cp_seg stages n dec r g) /\
    rest = cp_rest stages n dec r g (S (pos r)) /\
    exists st', epoch_step st act = Some st' /\ cp_seg_inv stages n dec g (cp_upd pos r) V st'.
  Proof.
    intros stages n dec g pos V st r act rest Hs Hr Hle Heq Hla Hi.
    destruct (Nat.lt_ge_cases (pos r) (length (cp_seg stages n dec r g))) as [Hlt|Hge].
    - rewrite cp_rest_head in Heq by exact Hlt. injection Heq as <- <-.
      split; [exact Hlt|]. split; [reflexivity|].
      apply cp_local_step; assumption.
    - assert (Hp : pos r = length (cp_seg stages n dec r g)) by lia.
      rewrite Hp, cp_rest_end in Heq. injection Heq as <- _. discriminate.
  Qed.

  Lemma cp_active_bar : forall stages n dec r g p b ps th rest,
    p <= length (cp_seg stages n dec r g) ->
    cp_rest stages n dec r g p = ActBarSync b ps th :: rest ->
    p = length (cp_seg stages n dec r g) /\ ActBarSync b ps th = cp_bar.
  Proof.
    intros stages n dec r g p b ps th rest Hle Heq.
    destruct (Nat.lt_ge_cases p (length (cp_seg stages n dec r g))) as [Hlt|Hge].
    - exfalso. rewrite cp_rest_head in Heq by exact Hlt. injection Heq as Ha _.
      pose proof (cp_seg_local stages n dec r g _ (nth_In _ cp_bar Hlt)) as Hl.
      rewrite Ha in Hl. discriminate.
    - assert (Hp : p = length (cp_seg stages n dec r g)) by lia. split; [exact Hp|].
      rewrite Hp, cp_rest_end in Heq. apply (f_equal (hd cp_bar)) in Heq. exact (eq_sym Heq).
  Qed.

  Lemma cp_bar_shape : forall stages n dec g pos b ps th,
    pos RoleT0 <= length (cp_seg stages n dec RoleT0 g) ->
    pos RoleT1 <= length (cp_seg stages n dec RoleT1 g) ->
    ps <> [] ->
    all_at_barrier b ps th [(RoleT0, cp_rest stages n dec RoleT0 g (pos RoleT0));
                            (RoleT1, cp_rest stages n dec RoleT1 g (pos RoleT1))] ->
    ActBarSync b ps th = cp_bar /\
    pos RoleT0 = length (cp_seg stages n dec RoleT0 g) /\
    pos RoleT1 = length (cp_seg stages n dec RoleT1 g).
  Proof.
    intros stages n dec g pos b ps th H0 H1 Hne Hall.
    destruct ps as [|p ps']; [contradiction|].
    destruct (Hall p (or_introl eq_refl)) as [rest Hl].
    assert (Hb : ActBarSync b (p :: ps') th = cp_bar).
    { apply cp_lookup2 in Hl as [[-> Hx]|[-> Hx]].
      - exact (proj2 (cp_active_bar _ _ _ _ _ _ _ _ _ _ H0 (eq_sym Hx))).
      - exact (proj2 (cp_active_bar _ _ _ _ _ _ _ _ _ _ H1 (eq_sym Hx))). }
    unfold cp_bar in Hb. inversion Hb; subst. split; [reflexivity|].
    destruct (Hall RoleT0 (or_introl eq_refl)) as [r0 E0].
    destruct (Hall RoleT1 (or_intror (or_introl eq_refl))) as [r1 E1].
    cbn [lookup_pc Nat.eqb RoleT0 RoleT1] in E0, E1. injection E0 as E0. injection E1 as E1.
    split; [exact (proj1 (cp_active_bar _ _ _ _ _ _ _ _ _ _ H0 E0))
           |exact (proj1 (cp_active_bar _ _ _ _ _ _ _ _ _ _ H1 E1))].
  Qed.

  Lemma cp_done_lookup : forall r a l,
    lookup_pc r [(RoleT0, @nil epoch_action); (RoleT1, [])] <> Some (a :: l).
  Proof. intros r a l H. apply cp_lookup2 in H as [[_ H]|[_ H]]; discriminate. Qed.

  Lemma cp_advance2 : forall (A B : list epoch_action),
    advance_barrier_pcs [RoleT0; RoleT1] [(RoleT0, cp_bar :: A); (RoleT1, cp_bar :: B)] =
    [(RoleT0, A); (RoleT1, B)].
  Proof. reflexivity. Qed.

  Lemma cp_ok_outcome : forall st a st', epoch_step st a = Some st' ->
    epoch_step_outcome st a = StepOk st'.
  Proof. intros. apply epoch_step_outcome_ok_iff. assumption. Qed.

  Lemma cp_conc_step : forall stages n dec st pcs st' pcs', stages >= 3 ->
    cp_conc_inv stages n dec st pcs -> conc_step st pcs (ConcOk st' pcs') ->
    cp_conc_inv stages n dec st' pcs' /\ cp_mu st' pcs' < cp_mu st pcs.
  Proof.
    intros stages n dec st pcs st' pcs' Hs Hinv Hstep.
    inversion Hstep as [? ? r act rest ? Hlk Hla Hok
                       | |
                       | ? ? b ps th ? Hne Hall Hok
                       |
                       | ? ? m mb ? Hmb Hlt Hok |]; subst.
    - destruct Hinv as [[g [pos [V [Hg [H0 [H1 [-> Hi]]]]]]] | [-> _]];
        [|exfalso; exact (cp_done_lookup _ _ _ Hlk)].
      apply epoch_step_outcome_ok_iff in Hok.
      apply cp_lookup2 in Hlk as [[-> Hx]|[-> Hx]].
      + destruct (cp_active_local stages n dec g pos V st RoleT0 act rest Hs ltac:(cbv; lia) H0
                    (eq_sym Hx) Hla Hi) as [Hlt [Hrest [st2 [Hst2 Hi2]]]].
        rewrite Hok in Hst2. injection Hst2 as <-.
        split.
        * left. exists g, (cp_upd pos RoleT0), V.
          split; [exact Hg|]. split; [rewrite cp_upd_same; lia|].
          split; [rewrite cp_upd_other by (unfold RoleT0, RoleT1; lia); exact H1|].
          split; [|exact Hi2].
          rewrite cp_upd_same, cp_upd_other by (unfold RoleT0, RoleT1; lia).
          rewrite Hrest. reflexivity.
        * unfold cp_mu. cbn [update_pc Nat.eqb RoleT0 RoleT1 fold_right snd]. rewrite <- Hx.
          cbn [length]. lia.
      + destruct (cp_active_local stages n dec g pos V st RoleT1 act rest Hs ltac:(cbv; lia) H1
                    (eq_sym Hx) Hla Hi) as [Hlt [Hrest [st2 [Hst2 Hi2]]]].
        rewrite Hok in Hst2. injection Hst2 as <-.
        split.
        * left. exists g, (cp_upd pos RoleT1), V.
          split; [exact Hg|]. split; [rewrite cp_upd_other by (unfold RoleT0, RoleT1; lia); exact H0|].
          split; [rewrite cp_upd_same; lia|].
          split; [|exact Hi2].
          rewrite cp_upd_same, cp_upd_other by (unfold RoleT0, RoleT1; lia).
          rewrite Hrest. reflexivity.
        * unfold cp_mu. cbn [update_pc Nat.eqb RoleT0 RoleT1 fold_right snd]. rewrite <- Hx.
          cbn [length]. lia.
    - destruct Hinv as [[g [pos [V [Hg [H0 [H1 [-> Hi]]]]]]] | [-> _]].
      2:{ exfalso. destruct ps as [|p ps']; [contradiction|].
          destruct (Hall p (or_introl eq_refl)) as [rest Hl]. exact (cp_done_lookup _ _ _ Hl). }
      destruct (cp_bar_shape stages n dec g pos b ps th H0 H1 Hne Hall) as [Hb [E0 E1]].
      rewrite Hb in Hok. apply epoch_step_outcome_ok_iff in Hok.
      unfold cp_bar in Hb. injection Hb as -> -> ->.
      destruct (cp_inv_bar stages n dec g pos V st Hs Hg E0 E1 Hi) as [st2 [Hst2 [Hmb2 Hnext]]].
      rewrite Hok in Hst2. injection Hst2 as <-.
      rewrite E0, E1, !cp_rest_end. change [0; 1] with [RoleT0; RoleT1]. rewrite cp_advance2.
      split.
      + destruct (Nat.le_gt_cases g n) as [Hgn|Hgn].
        * left. exists (S g), (fun _ => 0), (cp_vc st' RoleT0).
          split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact (Hnext Hgn)].
          rewrite !cp_segs_from_rest by lia. reflexivity.
        * right. assert (g = S n) as -> by lia. rewrite !cp_segs_from_end.
          split; [reflexivity | split; [exact Hmb2 | exact (cp_inv_bar_drained stages n dec pos V st st' E0 E1 Hi Hok)]].
      + unfold cp_mu. cbn [fold_right snd length]. lia.
    - exfalso. destruct Hinv as [[g [pos [V [_ [_ [_ [_ Hi]]]]]]] | [_ [Hm _]]].
      + rewrite (ci_mbars _ _ _ _ _ _ _ Hi m) in Hmb. discriminate.
      + rewrite Hm in Hmb. discriminate.
  Qed.

  Lemma cp_conc_no_err_step : forall stages n dec st pcs, stages >= 3 ->
    cp_conc_inv stages n dec st pcs -> ~ conc_step st pcs ConcErr.
  Proof.
    intros stages n dec st pcs Hs Hinv Herr.
    inversion Herr as [| | ? ? r act rest Hlk Hla He | | ? ? b ps th Hne Hall He | | ? ? m mb Hmb Hlt He];
      subst.
    - destruct Hinv as [[g [pos [V [Hg [H0 [H1 [-> Hi]]]]]]] | [-> _]];
        [|exact (cp_done_lookup _ _ _ Hlk)].
      apply cp_lookup2 in Hlk as [[-> Hx]|[-> Hx]].
      + destruct (cp_active_local stages n dec g pos V st RoleT0 act rest Hs ltac:(cbv; lia) H0
                    (eq_sym Hx) Hla Hi) as [_ [_ [st2 [Hst2 _]]]].
        rewrite (cp_ok_outcome _ _ _ Hst2) in He. discriminate.
      + destruct (cp_active_local stages n dec g pos V st RoleT1 act rest Hs ltac:(cbv; lia) H1
                    (eq_sym Hx) Hla Hi) as [_ [_ [st2 [Hst2 _]]]].
        rewrite (cp_ok_outcome _ _ _ Hst2) in He. discriminate.
    - destruct Hinv as [[g [pos [V [Hg [H0 [H1 [-> Hi]]]]]]] | [-> _]].
      2:{ destruct ps as [|p ps']; [contradiction|].
          destruct (Hall p (or_introl eq_refl)) as [rest Hl]. exact (cp_done_lookup _ _ _ Hl). }
      destruct (cp_bar_shape stages n dec g pos b ps th H0 H1 Hne Hall) as [Hb [E0 E1]].
      destruct (cp_inv_bar stages n dec g pos V st Hs Hg E0 E1 Hi) as [st2 [Hst2 _]].
      rewrite Hb, (cp_ok_outcome _ _ _ Hst2) in He. discriminate.
    - destruct Hinv as [[g [pos [V [_ [_ [_ [_ Hi]]]]]]] | [_ [Hm _]]].
      + rewrite (ci_mbars _ _ _ _ _ _ _ Hi m) in Hmb. discriminate.
      + rewrite Hm in Hmb. discriminate.
  Qed.

  Lemma cp_conc_progress : forall stages n dec st pcs, stages >= 3 ->
    cp_conc_inv stages n dec st pcs -> conc_complete st pcs \/ conc_can_progress st pcs.
  Proof.
    intros stages n dec st pcs Hs Hinv.
    destruct Hinv as [[g [pos [V [Hg [H0 [H1 [-> Hi]]]]]]] | [-> [Hm Hdr]]].
    - right.
      destruct (Nat.lt_ge_cases (pos RoleT0) (length (cp_seg stages n dec RoleT0 g))) as [L0|L0].
      { destruct (cp_local_step stages n dec g pos V st RoleT0 Hs ltac:(cbv; lia) L0 Hi)
          as [st2 [Hst2 _]].
        eexists st2, _. eapply (ConcStepLocalOk _ _ RoleT0).
        - cbn [lookup_pc Nat.eqb RoleT0]. rewrite cp_rest_head by exact L0. reflexivity.
        - apply (cp_seg_local stages n dec RoleT0 g). apply nth_In. exact L0.
        - apply cp_ok_outcome. exact Hst2. }
      destruct (Nat.lt_ge_cases (pos RoleT1) (length (cp_seg stages n dec RoleT1 g))) as [L1|L1].
      { destruct (cp_local_step stages n dec g pos V st RoleT1 Hs ltac:(cbv; lia) L1 Hi)
          as [st2 [Hst2 _]].
        eexists st2, _. eapply (ConcStepLocalOk _ _ RoleT1).
        - cbn [lookup_pc Nat.eqb RoleT0 RoleT1]. rewrite cp_rest_head by exact L1. reflexivity.
        - apply (cp_seg_local stages n dec RoleT1 g). apply nth_In. exact L1.
        - apply cp_ok_outcome. exact Hst2. }
      assert (E0 : pos RoleT0 = length (cp_seg stages n dec RoleT0 g)) by lia.
      assert (E1 : pos RoleT1 = length (cp_seg stages n dec RoleT1 g)) by lia.
      destruct (cp_inv_bar stages n dec g pos V st Hs Hg E0 E1 Hi) as [st2 [Hst2 _]].
      eexists st2, _. eapply (ConcStepBarrierOk _ _ 0 [RoleT0; RoleT1] 128).
      + discriminate.
      + intros r Hr. rewrite E0, E1, !cp_rest_end.
        destruct Hr as [<-|[<-|[]]]; eexists; reflexivity.
      + apply cp_ok_outcome. exact Hst2.
    - left. split; [|split].
      + intros r acts Hin. destruct Hin as [E|[E|[]]]; injection E as _ <-; reflexivity.
      + intros m mb Hmb. rewrite Hm in Hmb. discriminate.
      + exact Hdr.
  Qed.

  Lemma cp_conc_init : forall stages n dec, stages >= 3 ->
    cp_conc_inv stages n dec (cp_async_init_state stages) (cp_async_conc_pcs stages n dec).
  Proof.
    intros stages n dec Hs. left. exists 0, (fun _ => 0), (fun _ => 0).
    split; [lia|]. split; [lia|]. split; [lia|]. split.
    { unfold cp_async_conc_pcs. rewrite !cp_role_prog_rest. reflexivity. }
    constructor.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros m. reflexivity.
    - intros r x _. lia.
    - intros r _. reflexivity.
    - intros X. split; cbn; [intros w e H; discriminate | intros w e []].
    - intros X _. split; [intros [] | intros _; reflexivity].
    - intros X _ _ [H|H]; [lia | exfalso; exact (cp_touched0_zero _ _ _ H)].
    - intros _ X _ _. reflexivity.
    - intros k r' H. discriminate.
    - intros k r H. discriminate.
    - split; [left; reflexivity | intros r; repeat split].
  Qed.

  (** *** Main theorems: every interleaving of the two per-role programs *)

  Theorem cp_async_ring_concurrent_no_err : forall stages n dec o,
    stages >= 3 ->
    exec_concurrent (cp_async_init_state stages) (cp_async_conc_pcs stages n dec) o ->
    o <> ExecErr.
  Proof.
    intros stages n dec o Hs Hexec.
    refine (proj1 (concurrent_no_err (cp_conc_inv stages n dec) _ _ (cp_conc_init stages n dec Hs)
                     _ o Hexec)).
    intros st pcs Hi. split.
    - intros st' pcs' Hst. exact (proj1 (cp_conc_step stages n dec st pcs st' pcs' Hs Hi Hst)).
    - exact (cp_conc_no_err_step stages n dec st pcs Hs Hi).
  Qed.

  Theorem cp_async_ring_concurrent_complete : forall stages n dec,
    stages >= 3 ->
    let st0 := cp_async_init_state stages in
    let pcs0 := cp_async_conc_pcs stages n dec in
    (forall k st pcs, conc_reach_n k st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall k st pcs, conc_reach_n k st0 pcs0 st pcs -> k <= cp_mu st0 pcs0) /\
    (exists k st pcs, conc_reach_n k st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros stages n dec Hs st0 pcs0.
    apply (concurrent_complete (cp_conc_inv stages n dec) cp_mu st0 pcs0
             (cp_conc_init stages n dec Hs)).
    - intros st pcs st' pcs' Hi Hst. exact (cp_conc_step stages n dec st pcs st' pcs' Hs Hi Hst).
    - intros st pcs Hi. exact (cp_conc_progress stages n dec st pcs Hs Hi).
  Qed.

  (** *** The same facts for the projection of the typed program, for every
      oracle (every trip count and every [%wfull] decision sequence). *)

  Definition cp_async_typed_pcs (stages : nat) (bo : list nat -> bool) (tc : list nat -> nat)
    : role_pcs :=
    stmt_role_pcs cp_async_threads bo tc (cp_async_ring_cfg stages)
      [RoleT0; RoleT1] [RoleT0; RoleT1] false 0 (cp_async_ring_program stages).

  Corollary cp_async_ring_program_concurrent_no_err : forall stages bo tc o,
    stages >= 3 ->
    exec_concurrent (cp_async_init_state stages) (cp_async_typed_pcs stages bo tc) o ->
    o <> ExecErr.
  Proof.
    intros stages bo tc o Hs. unfold cp_async_typed_pcs. rewrite cp_async_program_projection.
    apply cp_async_ring_concurrent_no_err. exact Hs.
  Qed.

  Corollary cp_async_ring_program_concurrent_complete : forall stages bo tc,
    stages >= 3 ->
    let st0 := cp_async_init_state stages in
    let pcs0 := cp_async_typed_pcs stages bo tc in
    (forall k st pcs, conc_reach_n k st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall k st pcs, conc_reach_n k st0 pcs0 st pcs -> k <= cp_mu st0 pcs0) /\
    (exists k st pcs, conc_reach_n k st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros stages bo tc Hs st0 pcs0. unfold pcs0, cp_async_typed_pcs.
    rewrite cp_async_program_projection. apply cp_async_ring_concurrent_complete. exact Hs.
  Qed.

End CpAsyncConcurrentMain.

Section CpAsyncConcurrentLockstep.

  Ltac cp_ok_tac :=
    repeat match goal with
    | |- _ /\ _ => split
    | |- incl _ _ => let x := fresh in let H := fresh in intros x H; simpl in *; tauto
    | |- _ <> _ => discriminate
    | |- True => exact I
    | |- _ = _ -> _ => let H := fresh in intros H; discriminate
    | |- _ = _ => reflexivity
    end.

  Lemma cp_stage_issue_static : forall s,
    stmt_roles_ok [RoleT0; RoleT1] [RoleT0; RoleT1] (cp_async_stage_issue s) /\
    stmt_bar_scoped 2 [RoleT0; RoleT1] (cp_async_stage_issue s).
  Proof. intros s. cbn. cp_ok_tac. Qed.

  Lemma cp_program_roles_ok : forall stages,
    stmt_roles_ok [RoleT0; RoleT1] [RoleT0; RoleT1] (cp_async_ring_program stages).
  Proof.
    intros stages. unfold cp_async_ring_program.
    apply stmt_roles_ok_async_seq; [cp_ok_tac|].
    apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
    - unfold cp_async_prologue. apply stmt_roles_ok_async_seq; [cp_ok_tac|].
      apply Forall_app. split; [apply Forall_cons; [cbn; cp_ok_tac | apply Forall_nil]|].
      apply Forall_app. split.
      + apply Forall_map, Forall_forall. intros s _. apply cp_stage_issue_static.
      + repeat (apply Forall_cons; [cbn; cp_ok_tac|]). apply Forall_nil.
    - cbn [stmt_roles_ok]. split; [cp_ok_tac|]. unfold cp_async_loop_body.
      apply stmt_roles_ok_async_seq; [cp_ok_tac|].
      repeat (apply Forall_cons; [cbn; cp_ok_tac|]). apply Forall_nil.
    - unfold cp_async_drain. apply stmt_roles_ok_async_seq; [cp_ok_tac|].
      repeat (apply Forall_cons; [cbn; cp_ok_tac|]). apply Forall_nil.
  Qed.

  Lemma cp_program_bar_scoped : forall stages,
    stmt_bar_scoped 2 [RoleT0; RoleT1] (cp_async_ring_program stages).
  Proof.
    intros stages. unfold cp_async_ring_program.
    apply stmt_bar_scoped_async_seq.
    apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
    - unfold cp_async_prologue. apply stmt_bar_scoped_async_seq.
      apply Forall_app. split; [apply Forall_cons; [cbn; cp_ok_tac | apply Forall_nil]|].
      apply Forall_app. split.
      + apply Forall_map, Forall_forall. intros s _. apply cp_stage_issue_static.
      + repeat (apply Forall_cons; [cbn; cp_ok_tac|]). apply Forall_nil.
    - cbn [stmt_bar_scoped]. unfold cp_async_loop_body. apply stmt_bar_scoped_async_seq.
      repeat (apply Forall_cons; [cbn; cp_ok_tac|]). apply Forall_nil.
    - unfold cp_async_drain. apply stmt_bar_scoped_async_seq.
      repeat (apply Forall_cons; [cbn; cp_ok_tac|]). apply Forall_nil.
  Qed.

  Lemma cp_univ_nodup : NoDup [RoleT0; RoleT1].
  Proof.
    constructor; [intros [H|[]]; discriminate|]. constructor; [intros []|constructor].
  Qed.

  (** Whole typed program, lockstep semantics: no error for every [stages >= 3],
      every trip count and every [%wfull] decision (derived from the
      concurrent theorem through the projection). *)
  Corollary cp_async_ring_program_lockstep_no_err : forall stages o,
    stages >= 3 ->
    exec_stmt (cp_async_ring_cfg stages) [RoleT0; RoleT1] false 0
      (cp_async_ring_program stages) (cp_async_init_state stages) o ->
    o <> ExecErr.
  Proof.
    intros stages o Hs.
    apply (concurrent_safety_implies_lockstep_safety (cp_async_ring_cfg stages) [RoleT0; RoleT1]).
    - exact cp_univ_nodup.
    - apply cp_program_roles_ok.
    - apply cp_program_bar_scoped.
    - intros bo tc o' Hc. exact (cp_async_ring_program_concurrent_no_err stages bo tc o' Hs Hc).
  Qed.

  (** Every successful lockstep run of the typed program is one complete
      interleaving of [cp_async_conc_pcs] for some trip count and decisions. *)
  Corollary cp_async_ring_lockstep_ok_is_interleaving : forall stages st',
    exec_stmt (cp_async_ring_cfg stages) [RoleT0; RoleT1] false 0
      (cp_async_ring_program stages) (cp_async_init_state stages) (ExecOk st') ->
    exists n dec k,
      conc_reach_n k (cp_async_init_state stages) (cp_async_conc_pcs stages n dec)
        st' [(RoleT0, []); (RoleT1, [])].
  Proof.
    intros stages st' Hexec.
    destruct (lockstep_ok_interleaving _ _ _ _ _ _ _ _ cp_univ_nodup (cp_program_roles_ok stages) Hexec)
      as [bo [tc [k [Hr _]]]].
    exists (tc cp_loop_path), (fun j => bo (cp_branch_path j)), k.
    rewrite <- cp_async_program_projection. exact Hr.
  Qed.

End CpAsyncConcurrentLockstep.
