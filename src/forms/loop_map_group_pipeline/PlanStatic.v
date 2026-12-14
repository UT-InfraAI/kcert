(** * Static facts of a checked [loop.map_group_pipeline] plan used by the plan hypotheses (#1639 step 3b).
    [gp_ez_view]: the staged entry stages the staged input ([ge_view ez = gpp_z plan]).
    [gp_check_views]: the staged input is neither a kept intermediate nor an output, and no kept intermediate is an
    output (conjuncts of [group_pipeline_checkb]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameGroupRegion SameGroupSlice
  SameIndexNest SameGroupUnroll SameGroupKeepNest SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form PlanKernel.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_ez_view : forall iw params body zpos Rm padw plan ez rest,
  group_pipeline_check iw params body zpos Rm padw = Some plan -> gpp_entriesB plan = ez :: rest -> ge_view ez = gpp_z plan.
Proof.
  intros iw params body zpos Rm padw plan ez rest C Head; unfold group_pipeline_check in C.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p); [|discriminate]; injection C as <-.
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
  injection Ex as <-; cbn [gpp_entriesB gpp_z] in *; injection Head as <- _.
  destruct zs as [[cr cd] sz]; reflexivity.
Qed.

Lemma gp_check_views : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan ->
  ~ In (gpp_z plan) (gp_written plan) /\ (forall v, In v (gpp_ts plan) -> ~ In v (gpp_outs plan)).
Proof.
  intros iw params body zpos Rm padw plan C; unfold group_pipeline_check in C.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|]; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p) eqn:Cb; [|discriminate]; injection C as <-.
  unfold group_pipeline_checkb in Cb; repeat rewrite andb_true_iff in Cb.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split.
  - intros I; unfold gp_written in I; match goal with H : negb (memb (gpp_z p) _) = true |- _ => apply negb_true_iff in H; rewrite (memb_complete _ _ I) in H; discriminate end.
  - intros v Iv Io.
    match goal with H : forallb (fun t => negb (memb t (gpp_outs p))) (gpp_ts p) = true |- _ =>
      rewrite forallb_forall in H; specialize (H v Iv); apply negb_true_iff in H; rewrite (memb_complete _ _ Io) in H; discriminate end.
Qed.
