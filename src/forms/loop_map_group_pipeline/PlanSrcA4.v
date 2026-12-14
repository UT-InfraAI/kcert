(** * Phase A of one source group with its kept-intermediate-word cell facts (#1639 step 4, srcA part 5; mirror of PlanSrcB6).
    [gp_src_groupA_words] is PlanSrcA1.gp_src_groupA (same witnesses) plus, for every iteration [k] and every kept
    intermediate word it stores (view [w], kernel affine index [a]):
    - (i) [states KB] = [states (S k)] on the word (PlanSrcIter.gp_src_word_kept);
    - (ii) [states k] = [M0] on the word (PlanSrcG5.gp_src_word_before, then gp_word_before on the chain).
    The hypotheses are SourceFrames.Frames' (StageEnv discharges them) on the fuel-bounded chain. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredFuelMonotonicity.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexLoop SameGroupRegion SameGroupSlice
  SameGroupKeepForm SameGroupKeepNest.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Inject RunSpec PassCheck StoreEvents StageChain StageChainLe
  SourceFrame SourceFrames PlanSrcIter PlanSrc PrefixAgree PlanSrcB1 PlanSrcG5 PlanSrcA1.
Import ListNotations.
Open Scope Z_scope.

Section GroupWordsA.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Hypothesis Src : gp_source_facts plan.
Hypothesis Inj : gp_injectiveb plan = true.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Variables (sfuel:nat) (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Variables (galloc:nat -> nat) (goff:nat -> Z).
Hypothesis Chain : gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid.
Hypothesis zR_le : zR <= Rm.
Hypothesis views1 : forall w, In w (gp_load_views (gkf_body1 F)) \/ In w (gp_store_views (gkf_body1 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis views2 : forall w, In w (gp_load_views (gkf_body2 F)) \/ In w (gp_store_views (gkf_body2 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis alloc : forall w, In w (gpp_ts plan ++ gpp_outs plan) -> exists b d E, E0 w = Some b /\
  runtime_view_layout b = Some d /\ gp_dense32 d E /\ galloc w = view_allocation d /\ goff w = view_offset d.
Hypothesis distinct : forall w w', In w (gpp_ts plan ++ gpp_outs plan) -> In w' (gpp_ts plan ++ gpp_outs plan) ->
  galloc w = galloc w' -> w = w'.
Hypothesis ts_outs : forall w, In w (gpp_ts plan) -> ~ In w (gpp_outs plan).
Hypothesis rangeA : forall w a r j, In w (gpp_ts plan) -> gp_affine_of (gp_col_facts F) (gkf_body1 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KA * D -> 0 <= affine_value a r j < scalar_modulus Index64 Index.
Hypothesis rangeB : forall w a r j, In w (gpp_outs plan) -> gp_affine_of (gp_colB_facts F) (gkf_body2 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KB * D -> 0 <= affine_value a r j < scalar_modulus Index64 Index.
Local Notation Ls local k := (gp_extend local (gkf_i1 F) (ScalarBinding (Bits Index k))).

Theorem gp_src_groupA_words : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  let b := Z.of_nat o in let r := gp_row_of plan b in let d := gp_col_of plan b in
  exists local (states:nat -> byte_memory),
    gp_src_local Index64 cfg context plan E0 b local /\ local (gkf_i1 F) = None /\
    states 0%nat = s o /\ states (Z.to_nat KA) = mid o /\
    (forall k, (k < Z.to_nat KA)%nat ->
      eval_region_in_context sfuel Index64 cfg context YieldExit [] (gkf_body1 F) (Ls local (KA * d + Z.of_nat k))
        (states k) = Returned ([], states (S k)) /\
      existing_bindings_preserved E0 (Ls local (KA * d + Z.of_nat k)) /\
      existing_bindings_preserved local (Ls local (KA * d + Z.of_nat k)) /\
      affine_environment_models Index64 r (KA * d + Z.of_nat k) (gp_col_facts F) (Ls local (KA * d + Z.of_nat k)) /\
      sk_models Index64 Rm D r d (gpp_factsA plan) (Ls local (KA * d + Z.of_nat k))) /\
    (forall k w a A off, (k < Z.to_nat KA)%nat -> In w (gpp_ts plan) ->
      gp_affine_of (gp_col_facts F) (gpp_bodyA plan) w = Some a -> A = galloc w ->
      4 * (goff w + affine_value a r (KA * d + Z.of_nat k)) <= off < 4 * (goff w + affine_value a r (KA * d + Z.of_nat k)) + 4 ->
      phase_cell (states (Z.to_nat KA)) A off = phase_cell (states (S k)) A off /\
      phase_cell (states k) A off = phase_cell M0 A off).
Proof.
  intros o Ho; cbv zeta.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [Rm0 [D0 [KA0 _]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ check) as [Hlo1 [Hhi1 [Hone1 [_ [_ [_ [KAD [_ [Ts _]]]]]]]]].
  destruct (gp_factsA_shape _ _ _ _ _ _ _ check) as [FB Wf].
  destruct (gp_group_coords D o D0) as [Cr Cd].
  pose proof Chain as Ch; destruct Ch as [E [fP [rP [ER [Pref [_ [_ [Rows Cols]]]]]]]].
  assert (Hr : (o / Z.to_nat D < Z.to_nat zR)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  destruct (Rows _ Hr) as [Er0 [fs [rs [mS [Brow Setup]]]]].
  destruct (Cols o Ho) as [Ec [fc [local [rest [l1 [h1 [s1 [rest2 [l2 [h2 [s2 G]]]]]]]]]]].
  destruct G as [Bd [X [L1 [H1 [S1 [Loop1 [_ [_ [_ [_ [Fu _]]]]]]]]]]].
  rewrite Cr in Brow; rewrite Cd in Bd.
  assert (Rd : 0 <= Z.of_nat o mod D < D) by (apply Z.mod_pos_bound; lia).
  assert (Rr : 0 <= Z.of_nat o / D < zR) by (rewrite <- Cr; lia).
  destruct (gp_src_iterations Index64 cfg context F D E0 (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F) (gkf_body1 F) KA
    Hlo1 Hhi1 Hone1 KA0 KAD (Z.of_nat o / D) (Z.of_nat o mod D) fP rP E M0 Er0 fs rs mS (ER (o / Z.to_nat D)%nat) Ec fc
    (S rest) rest local (s o) l1 h1 s1 (s o) [] (mid o) Pref Brow Setup Bd X L1 H1 S1 Loop1 Rd)
    as [states [St0 [StN Iter]]].
  exists local, states.
  assert (SrcL : gp_src_local Index64 cfg context plan E0 (Z.of_nat o) local).
  { exists fP, rP, E, M0, Er0, fs, rs, (ER (o / Z.to_nat D)%nat), mS, Ec, fc, (S rest), (s o).
    unfold gp_row_of, gp_col_of; split; [exact Pref|split; [exact Brow|split; [exact Setup|split; [exact Bd|exact X]]]]. }
  assert (HM : scalar_modulus Index64 Index = 2^64) by reflexivity.
  assert (HH : scalar_half Index64 Index = 2^63) by reflexivity.
  rewrite HH in KAD.
  destruct (Iter 0%nat ltac:(lia)) as [l0 [B0 _]].
  destruct (gp_bind_fresh_inv _ _ _ _ B0) as [Ni _].
  split; [exact SrcL|split; [exact Ni|split; [exact St0|split; [exact StN|split]]]].
  { intros k Hk; destruct (Iter k Hk) as [local2 [Bk [Run [P0 Mf]]]].
  destruct (gp_bind_fresh_inv _ _ _ _ Bk) as [_ El].
  assert (Kr : 0 <= KA * (Z.of_nat o mod D) + Z.of_nat k < 2^64) by (clear - Rd Hk KAD KA0; nia).
  rewrite (gp_make_index _ Kr) in El; subst local2.
  unfold gp_row_of, gp_col_of.
  split; [exact (region_complete_more_fuel rest sfuel _ _ _ _ _ _ _ _ _ _ Fu Run)|].
  split; [exact P0|].
  split; [intros id v Ev; unfold gp_extend; destruct (Nat.eqb id (gkf_i1 F)) eqn:Q;
    [apply Nat.eqb_eq in Q; subst; rewrite Ni in Ev; discriminate|exact Ev]|].
  split; [exact Mf|].
  rewrite FB; apply sk_models_cons.
  - eapply sk_of_affine_sound; [split; lia|split; lia|].
    intros id ex I; apply Mf; right; exact I.
  - split; [exact Wf|exists (Z.of_nat k); split; [cbn [sk_lo sk_hi]; lia|]].
    unfold gp_extend; rewrite Nat.eqb_refl; unfold sk_value; cbn [sk_r sk_d]; f_equal; f_equal; f_equal; lia. }
  intros k w a A off Hk Iw Aff EA Off; unfold gp_row_of, gp_col_of in Off.
  assert (AffS : gp_affine_of (gp_col_facts F) (gkf_body1 F) w = Some a) by (rewrite (proj1 (proj1 Src w Iw)); exact Aff).
  assert (H_stores : forall w, In w (gp_store_views (gkf_body1 F)) -> In w (gpp_ts plan))
    by (intros w0 I; rewrite Ts; exact (gp_dedup_in _ _ I)).
  pose proof (KA0' := KA0).
  rewrite <- HH in KAD.
  split.
  - exact (gp_src_word_kept Index64 cfg context Ctx F D E0 (gkf_i1 F) (gkf_body1 F) KA KA0 zR galloc goff (gpp_ts plan)
      H_stores (fun w0 I => proj2 (proj1 Src w0 I)) views1 (fun w0 I => alloc w0 (in_or_app _ _ _ (or_introl I)))
      (fun w0 w1 I I' => distinct w0 w1 (in_or_app _ _ _ (or_introl I)) (in_or_app _ _ _ (or_introl I'))) rangeA
      (Z.of_nat o / D) (Z.of_nat o mod D) local states rest Rr Rd Iter k w a A off Hk Iw AffS EA Off).
  - rewrite (gp_src_word_before Index64 cfg context Ctx F D E0 (gkf_i1 F) (gkf_body1 F) KA zR galloc goff (gpp_ts plan) KA0
      H_stores (fun w0 I => proj2 (proj1 Src w0 I)) views1 (fun w0 I => alloc w0 (in_or_app _ _ _ (or_introl I)))
      (fun w0 w1 I I' => distinct w0 w1 (in_or_app _ _ _ (or_introl I)) (in_or_app _ _ _ (or_introl I'))) rangeA
      (Z.of_nat o / D) (Z.of_nat o mod D) local states rest Rr Rd Iter k w a A off Hk Iw AffS EA Off), St0.
    apply (proj1 (gp_word_before Index64 cfg context Ctx params sbody zpos Rm padw plan check Src Inj E0 M0 final zR s mid
      galloc goff (gp_chain_le_chain _ _ _ _ _ _ _ _ _ _ _ Chain) views1 views2 alloc distinct ts_outs rangeA rangeB o A off Ho)).
    exists w, a, (Z.of_nat k); split; [exact Iw|split; [exact Aff|split; [lia|split; [exact EA|exact Off]]]].
Qed.
End GroupWordsA.
