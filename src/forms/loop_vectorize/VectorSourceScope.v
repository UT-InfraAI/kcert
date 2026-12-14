(** * Checked SSA scope supplies actual parent freshness.
    Argument bindings and pure prefixes contain only checked identifiers.
    Original body locals remain absent before either loop enters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import LaunchContext KernelArguments StaticScratch ThreadStep FixedViews.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence execution.SequentialIterationControl vector.VectorMacroProjection.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal VectorGroupHeaderTotal.
Import ListNotations.

Theorem vector_bounded_region_monotone : forall body first second,
  (first<=second)%nat -> bounded_elementwise_region first body -> bounded_elementwise_region second body.
Proof.
  induction body as [kind ids|instruction following IH];intros first second Hbound Hbody.
  - destruct kind,ids;cbn in Hbody|-*;try contradiction;exact I.
  - destruct Hbody as [[ids [Eids Hids]] Htail];split;[|eapply IH;eassumption].
    exists ids;split;[exact Eids|].
    unfold identities_below in Hids|-*;apply Forall_forall;intros id Hin.
    apply Nat.lt_le_trans with (m:=first);[exact ((proj1 (Forall_forall _ _) Hids) id Hin)|exact Hbound].
Qed.

Theorem vector_bounded_region_primitive : forall body bound,
  bounded_elementwise_region bound body -> primitive_iteration_region body.
Proof.
  induction body as [kind ids|instruction following IH];intros bound Hbody.
  - destruct kind,ids;cbn in Hbody|-*;try contradiction;exact I.
  - destruct Hbody as [[ids [Eids Hids]] Htail];split;[|eapply IH;exact Htail].
    destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity.
Qed.

Theorem vector_bounded_region_fixed_views : forall body bound,
  bounded_elementwise_region bound body -> fixed_views_region body=true.
Proof.
  induction body as [kind ids|instruction following IH];intros bound Hbody;[reflexivity|].
  destruct Hbody as [[ids [Eids Hids]] Htail];cbn [fixed_views_region];rewrite (IH _ Htail),Bool.andb_true_r.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity.
Qed.

Theorem vector_argument_environment_bounded : forall parameters values arguments cutoff,
  attach_arguments parameters values=Returned arguments ->
  Forall (fun parameter=>(fst parameter<cutoff)%nat) parameters ->
  vector_environment_bounded cutoff (argument_environment arguments).
Proof.
  intros parameters values arguments cutoff E Hparameters id Hid.
  apply lookup_argument_absent;intros Hin.
  destruct (attach_arguments_exact _ _ _ E) as [Esignature Evalues].
  assert (Eids:argument_ids arguments=map fst parameters).
  { rewrite <-Esignature;unfold argument_ids,argument_signature;rewrite map_map;reflexivity. }
  rewrite Eids in Hin;apply in_map_iff in Hin as [[other ty] [Eid Hin]];cbn in Eid;subst other.
  pose proof ((proj1 (Forall_forall _ _) Hparameters) (id,ty) Hin);cbn in H;lia.
Qed.

Theorem vector_common_prefix_results_bounded : forall prefix bound,
  forallb (bounded_scalar_prefix_instructionb bound) prefix=true ->
  Forall (fun id=>(id<bound)%nat) (flat_map instruction_result_ids prefix).
Proof.
  induction prefix as [|instruction following IH];intros bound E;[constructor|].
  cbn [forallb] in E;apply Bool.andb_true_iff in E as [Ehead Etail].
  cbn [flat_map];apply Forall_app;split;[|apply IH;exact Etail].
  destruct instruction;cbn [bounded_scalar_prefix_instructionb] in Ehead;try discriminate.
  2:apply Bool.andb_true_iff in Ehead as [_ Ehead].
  all:cbn [bounded_elementwise_instructionb elementwise_instruction_ids forallb] in Ehead;
    apply Bool.andb_true_iff in Ehead as [Hresult Hoperands];apply Nat.ltb_lt in Hresult.
  all:cbn [instruction_result_ids];constructor;[exact Hresult|constructor].
Qed.

Theorem vector_source_local_scope : forall parameters values arguments prefix local_ids iw context parent,
  attach_arguments parameters values=Returned arguments ->
  NoDup (map fst parameters++flat_map instruction_result_ids prefix++local_ids) ->
  eval_pure_prefix iw context prefix (argument_environment arguments)=Returned parent ->
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) /\
  (forall id,In id local_ids -> parent id=None).
Proof.
  intros parameters values arguments prefix local_ids iw context parent Earguments Hunique Eprefix.
  assert (Hseparate:forall id,In id (map fst parameters++flat_map instruction_result_ids prefix) -> ~In id local_ids).
  { intros id Hin;eapply nodup_append_separates;[rewrite <-app_assoc;exact Hunique|exact Hin]. }
  split.
  - intros id ty Hin;eapply Hseparate;apply in_or_app;left;apply in_map_iff;exists (id,ty);split;[reflexivity|exact Hin].
  - intros id Hlocal.
    rewrite (vector_pure_scalar_prefix_scope prefix iw context (argument_environment arguments) parent id).
    + apply lookup_argument_absent;intros Hin.
      destruct (attach_arguments_exact _ _ _ Earguments) as [Esignature Evalues].
      assert (Eids:argument_ids arguments=map fst parameters).
      { rewrite <-Esignature;unfold argument_ids,argument_signature;rewrite map_map;reflexivity. }
      rewrite Eids in Hin;apply (Hseparate id);[apply in_or_app;left;exact Hin|exact Hlocal].
    + intros Hin;apply (Hseparate id);[apply in_or_app;right;exact Hin|exact Hlocal].
    + exact Eprefix.
Qed.

Theorem vector_generated_parent_bounded : forall prefix parameters values arguments cutoff iw context parent,
  attach_arguments parameters values=Returned arguments ->
  Forall (fun parameter=>(fst parameter<cutoff)%nat) parameters ->
  Forall (fun id=>(id<cutoff)%nat) (flat_map instruction_result_ids prefix) ->
  eval_pure_prefix iw context prefix (argument_environment arguments)=Returned parent ->
  vector_environment_bounded cutoff parent.
Proof.
  intros prefix parameters values arguments cutoff iw context parent Earguments Hparameters Hresults Eprefix.
  eapply vector_pure_prefix_bounded_environment;
    [eapply vector_argument_environment_bounded;[exact Earguments|exact Hparameters]|exact Hresults|exact Eprefix].
Qed.
