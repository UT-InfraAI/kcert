(** * srcB reduced to its memory facts (#1639 step 4, srcB part 5).
    Witnesses for [PlanIterB2.gp_srcB] of a thread of block [b]: [local] (group [b]'s source environment after [X]),
    [Etop := E0], [Reads]/[Wr] the allocations of the [gp_lvB]/[gp_svB] views in [E0], [Dw := False], and
    [sig := gp_sigB ..] (PlanSrcB2: group [b]'s source phase-B states moved to the kernel thread context, on [fz]
    outside the caller allocations). [gp_srcB_reduce] proves every conjunct of [gp_srcB] except the three memory
    facts: [gr_entry_ok] of the redirected entries, [rmem] and the output words, which stay premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents
  Trace Interleaving Barrier FixedViews.
From Kcert.Analyses.memory Require Import GlobalMemoryContext IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.phases Require Import PhaseRun PlanBuild PhasePlan.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexMemory SameGroupEffect SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect GroupContext.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Inject RunSpec PassCheck SourceFrames Frame PlanSrc
  PlanIterB2 PrefixX PlanSrcB2.
Import ListNotations.
Open Scope Z_scope.

Definition gp_ReadsB (E0:runtime_environment) (plan:group_pipeline_plan) (A:nat) : Prop :=
  exists v b d, gp_lvB plan v = true /\ E0 v = Some b /\ runtime_view_layout b = Some d /\ view_allocation d = A.
Definition gp_WrB (E0:runtime_environment) (plan:group_pipeline_plan) (A:nat) : Prop :=
  exists v b d, gp_svB plan v = true /\ E0 v = Some b /\ runtime_view_layout b = Some d /\ view_allocation d = A.

Lemma gp_preserved_trans : forall a b c, existing_bindings_preserved a b -> existing_bindings_preserved b c ->
  existing_bindings_preserved a c.
Proof. intros a b c P Q id v E; exact (Q id v (P id v E)). Qed.

Lemma gp_src_local_preserve : forall cfg ctx plan E0 b local, gp_src_local Index64 cfg ctx plan E0 b local ->
  existing_bindings_preserved E0 local.
Proof.
  intros cfg ctx plan E0 b local Src.
  destruct Src as [fP [rP [E [m1 [Er0 [fs [rs [ER [m2 [Ec [fc [rx [m3 G]]]]]]]]]]]]].
  destruct G as [P1 [B1 [P2 [B2 P3]]]].
  eapply gp_preserved_trans; [exact (gp_preserve _ _ _ _ _ _ _ _ _ _ P1)|].
  eapply gp_preserved_trans; [exact (bind_fresh_preserves_existing _ _ _ _ B1)|].
  eapply gp_preserved_trans; [exact (gp_preserve _ _ _ _ _ _ _ _ _ _ P2)|].
  eapply gp_preserved_trans; [exact (bind_fresh_preserves_existing _ _ _ _ B2)|].
  exact (gp_preserve _ _ _ _ _ _ _ _ _ _ P3).
Qed.

Lemma gp_headers_present : forall m n id, memory_headers_equal m n -> m id <> None -> n id <> None.
Proof.
  intros m n id H N E; specialize (H id); rewrite E in H; destruct (m id); [discriminate|exact (N eq_refl)].
Qed.

Section Reduce.
Variables (settings:interleaving_settings) (memory:byte_memory) (plan:group_pipeline_plan) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (serial_end:Z -> byte_memory) (Rm:Z) (sfuel:nat).
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment) (M0:byte_memory).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Local Notation outs := (gpp_outs plan).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation envA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation envB envA thread :=
  (gp_envB plan envA (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation EB envP thread := (envB (envA envP thread) thread).
Local Notation Ls local k := (gp_extend local (gkf_i2 F) (ScalarBinding (Bits Index k))).
Local Notation word thread := (gp_wordB plan galloc goff (thread_block thread)).
Hypothesis H_cfg : cfg = scfg.
Hypothesis Sctx : check_execution_context Index64 sctx = Returned tt.
Hypothesis FreeB : gp_identity_freeb (gkf_body2 F) = true.
Hypothesis H_bound : forall v, In v (gp_load_views (gkf_body2 F)) \/ In v (gp_store_views (gkf_body2 F)) ->
  exists b d, E0 v = Some b /\ runtime_view_layout b = Some d.
Hypothesis H_present : forall v b d, In v (gp_load_views (gkf_body2 F)) \/ In v (gp_store_views (gkf_body2 F)) ->
  E0 v = Some b -> runtime_view_layout b = Some d -> M0 (view_allocation d) <> None.
Hypothesis H_outs : forall v, In v outs -> In v (gp_store_views (gkf_body2 F)).

Theorem gp_srcB_reduce : forall thread envP fz local (states:nat -> byte_memory),
  let b := thread_block thread in let r := gp_row_of plan b in let d := gp_col_of plan b in
  0 <= r < Rm -> check_execution_context Index64 (plan_context settings thread) = Returned tt ->
  memory_global_domains (states 0%nat) -> memory_headers_equal M0 (states 0%nat) ->
  gp_src_local Index64 scfg sctx plan E0 b local -> local (gkf_i2 F) = None ->
  (forall k, (k < Z.to_nat KB)%nat ->
     eval_region_in_context sfuel Index64 scfg sctx YieldExit [] (gkf_body2 F) (Ls local (KB * d + Z.of_nat k))
       (states k) = Returned ([], states (S k)) /\
     existing_bindings_preserved local (Ls local (KB * d + Z.of_nat k)) /\
     affine_environment_models Index64 r (KB * d + Z.of_nat k) (gp_colB_facts F) (Ls local (KB * d + Z.of_nat k)) /\
     sk_models Index64 Rm D r d (gpp_factsB plan) (Ls local (KB * d + Z.of_nat k))) ->
  0 < KB ->
  let sig := gp_sigB scfg (plan_context settings thread) sfuel (gkf_body2 F) (gkf_i2 F) local (KB * d) states fz in
  (forall e, In e (gpp_entriesB plan) -> gr_entry_ok Index64 E0 (EB envP thread) (gp_WrB E0 plan) r d e) ->
  (forall o m, (o < Z.to_nat KB)%nat -> memory_headers_equal memory m ->
     (forall A off, (forall v, In v outs -> A <> galloc v) -> phase_cell m A off = phase_cell fz A off) ->
     rmem Index64 cfg (plan_context settings thread) (gpp_entriesB plan) E0 (EB envP thread) (gp_ReadsB E0 plan) r d
       (sig o) m) ->
  (forall o A c i, (o < Z.to_nat KB)%nat -> word thread (Z.of_nat o) A c A c -> 0 <= i < 4 ->
     phase_cell (serial_end b) A (4 * c + i) = phase_cell (sig (S o)) A (4 * c + i) /\
     phase_cell (sig o) A (4 * c + i) = phase_cell fz A (4 * c + i)) ->
  gp_srcB settings memory plan rows galloc goff serial_end Rm sfuel scfg sctx E0 thread envP fz local E0
    (gp_ReadsB E0 plan) (gp_WrB E0 plan) (fun _ => False) sig.
Proof.
  intros thread envP fz local states b r d Rr Kctx G0 H0 Src Ni Iter KB0 sig Entry Rmem Word.
  pose proof (gp_src_local_preserve _ _ _ _ _ _ Src) as P0.
  assert (Views : frame_views local (gp_Sa states) (gkf_body2 F)).
  { assert (One : forall v, In v (gp_load_views (gkf_body2 F)) \/ In v (gp_store_views (gkf_body2 F)) ->
              exists bv dv, local v = Some bv /\ runtime_view_layout bv = Some dv /\ gp_Sa states (view_allocation dv)).
    { intros v I; destruct (H_bound v I) as [bv [dv [Bv Lv]]]; exists bv, dv.
      split; [exact (P0 v bv Bv)|split; [exact Lv|]].
      exact (gp_headers_present M0 (states 0%nat) _ H0 (H_present v bv dv I Bv Lv)). }
    split; intros v I; [exact (One v (or_introl I))|exact (One v (or_intror I))]. }
  pose proof (gp_sigB_spec scfg sctx (plan_context settings thread) Sctx Kctx sfuel
    (gkf_body2 F) (gkf_i2 F) local (KB * d) (Z.to_nat KB) states fz FreeB
    (fun k Hk => proj1 (Iter k Hk)) (fun k Hk => proj1 (proj2 (Iter k Hk))) G0 Views (Z.to_nat KB) (Nat.le_refl _))
    as [_ [_ [_ [_ Runs]]]].
  unfold gp_srcB; cbv zeta; fold b r d.
  split; [exact Src|split; [exact Rr|]].
  assert (Shift : forall k, KB * d <= k < KB * d + KB -> (Z.to_nat (k - KB * d) < Z.to_nat KB)%nat /\
            KB * d + Z.of_nat (Z.to_nat (k - KB * d)) = k) by (intros k Hk; split; lia).
  split.
  { intros v Lv; pose proof Lv as Lv'; unfold gp_lvB in Lv; apply andb_true_iff in Lv as [Lv _]; apply memb_sound in Lv.
    destruct (H_bound v (or_introl Lv)) as [bv [dv [Bv Dv]]]; exists bv, dv; split; [exact Bv|split; [exact Dv|]].
    exists v, bv, dv; auto. }
  split.
  { intros v Sv; pose proof Sv as Sv'; unfold gp_svB in Sv; apply memb_sound in Sv.
    destruct (H_bound v (or_intror (H_outs v Sv))) as [bv [dv [Bv Dv]]]; exists bv, dv; split; [exact Bv|split; [exact Dv|]].
    exists v, bv, dv; auto. }
  split; [exact Entry|].
  split; [intros id _ F0; exact F0|].
  split; [intros v b0 dv _ _ _ F0; exact F0|].
  split; [exact P0|split; [exact Ni|]].
  split; [intros k Hk; destruct (Shift k Hk) as [Lk Ek]; rewrite <- Ek; exact (proj2 (proj2 (proj2 (Iter (Z.to_nat (k - KB * d)) Lk))))|].
  split; [intros k Hk; destruct (Shift k Hk) as [Lk Ek]; rewrite <- Ek; exact (proj1 (proj2 (proj2 (Iter (Z.to_nat (k - KB * d)) Lk))))|].
  split; [intros o Ho; rewrite H_cfg; exact (Runs o Ho)|].
  split; [exact Rmem|].
  split; [exact Word|].
  intros v _ F0; exact F0.
Qed.
End Reduce.
