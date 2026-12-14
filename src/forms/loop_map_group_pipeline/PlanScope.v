(** * The source scope covers the phase-B column facts' ids (#1639 step 3b; PlanThreadB's [scope_colB]).
    [gpp_scope] is [gp_dedup (gp_region_ids body ++ map fst params)] (Form.group_pipeline_extract); the ids of
    [gp_colB_facts F] (resp. [gp_col_facts F]) are the inner induction [gkf_i2] ([gkf_i1]), the row induction and
    results of prefix/setup instructions, all of which occur in the source body's region ids. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameGroupRegion SameGroupSlice
  SameIndexIteration SameIndexNest SameGroupUnroll SameGroupKeepNest SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Inject.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_dedup_in : forall l x, In x l -> In x (gp_dedup l).
Proof.
  induction l as [|a l IH]; intros x I; [destruct I|cbn [gp_dedup]].
  destruct (memb a l) eqn:M.
  - destruct I as [<-|I]; [|exact (IH x I)].
    apply IH; unfold memb in M; apply existsb_exists in M as [y [Iy E]]; apply Nat.eqb_eq in E; subst; exact Iy.
  - destruct I as [<-|I]; [left; reflexivity|right; exact (IH x I)].
Qed.

Lemma gp_ids_fold_tail : forall code R x, In x (gp_region_ids R) -> In x (gp_region_ids (fold_right RegionDo R code)).
Proof.
  induction code as [|i code IH]; intros R x I; [exact I|].
  cbn [fold_right gp_region_ids]; apply in_or_app; right; exact (IH R x I).
Qed.

Lemma gp_ids_fold_instr : forall code R i x, In i code -> In x (gp_region_ids (RegionDo i (RegionEnd YieldExit []))) ->
  In x (gp_region_ids (fold_right RegionDo R code)).
Proof.
  induction code as [|j code IH]; intros R i x Ii Ix; [destruct Ii|].
  cbn [fold_right gp_region_ids]; destruct Ii as [<-|Ii].
  - cbn [gp_region_ids] in Ix; rewrite app_nil_r in Ix; apply in_or_app; left; exact Ix.
  - apply in_or_app; right; exact (IH R i x Ii Ix).
Qed.

Lemma gp_facts_keys : forall code acc id ex, In (id, ex) (affine_prefix_facts acc code) ->
  (exists e, In (id, e) acc) \/ exists i, In i code /\ In id (gp_region_ids (RegionDo i (RegionEnd YieldExit []))).
Proof.
  induction code as [|i code IH]; intros acc id ex I; [left; exists ex; exact I|].
  cbn [affine_prefix_facts] in I; destruct (IH _ _ _ I) as [[e Ie]|[j [Ij Xj]]].
  - destruct i; cbn [affine_instruction_facts] in Ie; try (left; exists e; exact Ie).
    destruct (derive_affine_scalar acc operation operands); [|left; exists e; exact Ie].
    destruct Ie as [E|Ie]; [|left; exists e; exact Ie].
    injection E as -> _; right; exists (ScalarInstruction id operation operands); split; [left; reflexivity|cbn; left; reflexivity].
  - right; exists j; split; [right; exact Ij|exact Xj].
Qed.

Lemma gp_extract_scope : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan ->
  gpp_scope plan = gp_dedup (gp_region_ids body ++ map fst params).
Proof.
  intros iw params body zpos Rm padw plan Check; unfold group_pipeline_check in Check.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p); [|discriminate]; injection Check as <-.
  unfold group_pipeline_extract in Ex.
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
Qed.

Section Scope.
Variables (iw:Scalar.index_width) (params:list (nat*runtime_type)) (body:structured_region) (zpos:nat) (Rm padw:Z).
Variable plan:group_pipeline_plan.
Hypothesis check : group_pipeline_check iw params body zpos Rm padw = Some plan.
Local Notation F := (gpp_F plan).

Lemma gp_scope_body : forall x, In x (gp_region_ids body) -> In x (gpp_scope plan).
Proof.
  intros x I; rewrite (gp_extract_scope _ _ _ _ _ _ _ check); apply gp_dedup_in, in_or_app; left; exact I.
Qed.

(** The ids around the two phase loops: the row induction, prefix/setup instructions, both inner inductions. *)
Lemma gp_scope_parts :
  In (gkf_row F) (gpp_scope plan) /\ In (gkf_i1 F) (gpp_scope plan) /\ In (gkf_i2 F) (gpp_scope plan) /\
  (forall i x, In i (gkf_prefix F) \/ In i (gkf_setup F) -> In x (gp_region_ids (RegionDo i (RegionEnd YieldExit []))) ->
     In x (gpp_scope plan)).
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [Body _].
  cbv zeta in Body.
  set (two := two_loop_region (gkf_X F) (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F) (gkf_body1 F)
       (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) (gkf_i2 F) (gkf_body2 F)) in Body.
  set (rowr := row_region (gkf_setup F) (gkf_dlower F) (gkf_dupper F) (gkf_dstep F) (gkf_d F) two).
  assert (Outer : forall x, In x (gp_region_ids (RegionDo (ForInstruction (gkf_lower F) (gkf_upper F) (gkf_step F) (gkf_row F)
      [] [] [] [] rowr) (RegionEnd ReturnExit []))) -> In x (gpp_scope plan)).
  { intros x I; apply gp_scope_body; rewrite Body; unfold nest_region, flat_region; apply gp_ids_fold_tail; exact I. }
  assert (InRow : forall x, In x (gp_region_ids rowr) -> In x (gpp_scope plan)).
  { intros x I; apply Outer; cbn [gp_region_ids]; apply in_or_app; left; do 4 right; cbn [app]; exact I. }
  assert (InTwo : forall x, In x (gp_region_ids (RegionDo (ForInstruction (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F)
      [] [] [] [] (gkf_body1 F)) (RegionDo (ForInstruction (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) (gkf_i2 F) [] [] [] []
      (gkf_body2 F)) (RegionEnd YieldExit [])))) -> In x (gpp_scope plan)).
  { intros x I; apply InRow; unfold rowr, row_region; apply gp_ids_fold_tail; cbn [gp_region_ids]; apply in_or_app; left.
    do 4 right; cbn [app]; unfold two, two_loop_region; apply gp_ids_fold_tail; exact I. }
  split; [apply Outer; cbn; right; right; right; left; reflexivity|].
  split; [apply InTwo; cbn; right; right; right; left; reflexivity|].
  split; [apply InTwo; cbn [gp_region_ids app]; repeat first [left; reflexivity|apply in_or_app; right|right]|].
  intros i x [Ii|Ii] Ix.
  - apply gp_scope_body; rewrite Body; unfold nest_region, flat_region; exact (gp_ids_fold_instr _ _ i x Ii Ix).
  - apply InRow; unfold rowr, row_region; exact (gp_ids_fold_instr _ _ i x Ii Ix).
Qed.

Theorem gp_scope_colB : forall id ex, In (id, ex) (gp_colB_facts F) -> In id (gpp_scope plan).
Proof.
  destruct gp_scope_parts as [Row [_ [I2 Code]]].
  intros id ex [E|I]; [injection E as E1 _; rewrite <- E1; exact I2|].
  destruct (gp_facts_keys _ _ _ _ I) as [[e [E|Ie]]|[i [Ii Xi]]].
  - injection E as E1 _; rewrite <- E1; exact Row.
  - destruct (gp_facts_keys _ _ _ _ Ie) as [[e' []]|[i [Ii Xi]]]; exact (Code i id (or_introl Ii) Xi).
  - exact (Code i id (or_intror Ii) Xi).
Qed.

Theorem gp_scope_colA : forall id ex, In (id, ex) (gp_col_facts F) -> In id (gpp_scope plan).
Proof.
  destruct gp_scope_parts as [Row [I1 [_ Code]]].
  intros id ex [E|I]; [injection E as E1 _; rewrite <- E1; exact I1|].
  destruct (gp_facts_keys _ _ _ _ I) as [[e [E|Ie]]|[i [Ii Xi]]].
  - injection E as E1 _; rewrite <- E1; exact Row.
  - destruct (gp_facts_keys _ _ _ _ Ie) as [[e' []]|[i [Ii Xi]]]; exact (Code i id (or_introl Ii) Xi).
  - exact (Code i id (or_intror Ii) Xi).
Qed.
End Scope.
