(** * Phase A of one source group, iteration by iteration, at the plan fuel (#1639 step 4, srcA part 1, mirror of PlanSrcB1).
    From the fuel-bounded chain ([StageChainLe.gp_chain_le] at [sfuel]): group [o]'s source environment after the
    column setup [X] ([gp_src_local], so [local] is what PlanIterA2's [gp_srcA] calls [local]), [i1] unbound in it,
    and phase A's [KA] body runs at fuel [sfuel] from [states k] to [states (S k)] in [Ls local (KA*d + k)], which
    keeps [E0], models the column facts [gp_col_facts] at [(r, KA*d + k)] and the slice facts [gpp_factsA]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredFuelMonotonicity.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexLoop SameGroupRegion SameGroupSlice
  SameGroupKeepForm SameGroupKeepNest.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Inject RunSpec PassCheck StageChain StageChainLe
  SourceFrame SourceFrames PlanSrcIter PlanSrc PrefixAgree PlanSrcB1.
Import ListNotations.
Open Scope Z_scope.

(** The checked shape of phase A's slice facts. *)
Lemma gp_factsA_shape : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan ->
  let f := {| sk_r := 0; sk_d := gpp_KA plan; sk_lo := 0; sk_hi := gpp_KA plan - 1 |} in
  gpp_factsA plan = (gkf_i1 (gpp_F plan), f) :: gp_row_facts iw Rm (gpp_D plan) (gpp_F plan) /\ sk_wfb iw Rm (gpp_D plan) f = true.
Proof.
  intros iw params body zpos Rm padw plan C; unfold group_pipeline_check in C.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p) eqn:Cb; [|discriminate]; injection C as <-.
  split.
  - unfold group_pipeline_extract in Ex.
    destruct (describe_group_keep_fused body) as [F|]; [|discriminate].
    destruct (nth_error (map fst params) zpos) as [z|]; [|discriminate].
    destruct (literal_of _ (gkf_dupper F)) as [zD|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo1 F)) as [e1|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo2 F)) as [e2|]; [|discriminate].
    destruct (gr_infer _) as [zs|]; [|discriminate].
    destruct (gp_infer_all _ _ _ _ _ _) as [ts|]; [|discriminate].
    destruct (gr_redirect _ _ _ (gkf_body1 F)) as [bA n1].
    destruct (gr_redirect _ _ n1 (gkf_body2 F)) as [bB n2].
    injection Ex as <-; reflexivity.
  - unfold group_pipeline_checkb in Cb; repeat rewrite andb_true_iff in Cb.
    repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption.
Qed.


Section GroupA.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Variables (sfuel:nat) (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Hypothesis Chain : gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid.
Hypothesis zR_le : zR <= Rm.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation Ls local k := (gp_extend local (gkf_i1 F) (ScalarBinding (Bits Index k))).

Theorem gp_src_groupA : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  let b := Z.of_nat o in let r := gp_row_of plan b in let d := gp_col_of plan b in
  exists local (states:nat -> byte_memory),
    gp_src_local Index64 cfg context plan E0 b local /\ local (gkf_i1 F) = None /\
    states 0%nat = s o /\ states (Z.to_nat KA) = mid o /\
    forall k, (k < Z.to_nat KA)%nat ->
      eval_region_in_context sfuel Index64 cfg context YieldExit [] (gkf_body1 F) (Ls local (KA * d + Z.of_nat k))
        (states k) = Returned ([], states (S k)) /\
      existing_bindings_preserved E0 (Ls local (KA * d + Z.of_nat k)) /\
      existing_bindings_preserved local (Ls local (KA * d + Z.of_nat k)) /\
      affine_environment_models Index64 r (KA * d + Z.of_nat k) (gp_col_facts F) (Ls local (KA * d + Z.of_nat k)) /\
      sk_models Index64 Rm D r d (gpp_factsA plan) (Ls local (KA * d + Z.of_nat k)).
Proof.
  intros o Ho; cbv zeta.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [Rm0 [D0 [KA0 _]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ check) as [Hlo1 [Hhi1 [Hone1 [_ [_ [_ [KAD _]]]]]]].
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
  assert (Src : gp_src_local Index64 cfg context plan E0 (Z.of_nat o) local).
  { exists fP, rP, E, M0, Er0, fs, rs, (ER (o / Z.to_nat D)%nat), mS, Ec, fc, (S rest), (s o).
    unfold gp_row_of, gp_col_of; split; [exact Pref|split; [exact Brow|split; [exact Setup|split; [exact Bd|exact X]]]]. }
  assert (HM : scalar_modulus Index64 Index = 2^64) by reflexivity.
  assert (HH : scalar_half Index64 Index = 2^63) by reflexivity.
  rewrite HH in KAD.
  destruct (Iter 0%nat ltac:(lia)) as [l0 [B0 _]].
  destruct (gp_bind_fresh_inv _ _ _ _ B0) as [Ni _].
  split; [exact Src|split; [exact Ni|split; [exact St0|split; [exact StN|]]]].
  intros k Hk; destruct (Iter k Hk) as [local2 [Bk [Run [P0 Mf]]]].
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
    unfold gp_extend; rewrite Nat.eqb_refl; unfold sk_value; cbn [sk_r sk_d]; f_equal; f_equal; f_equal; lia.
Qed.
End GroupA.
