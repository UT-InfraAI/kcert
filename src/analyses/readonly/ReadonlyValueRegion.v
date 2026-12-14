(** * Checked readonly typed regions under launch scope.
    Compose completion, defined scalar results, and unchanged memory. This
    certificate can describe a serial fold inside one output owner. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree readonly.ReadonlyRegion.

Record checked_readonly_value_region iw scope expected facts types region := {
  readonly_value_tree:contextual_value_tree iw scope expected facts types region;
  readonly_value_effect:readonly_regionb region=true;
}.
Definition certify_readonly_value_region iw scope
  (instruction_checker:forall facts instruction,option (contextual_instruction_admission iw scope facts instruction))
  expected facts types region :
  option (checked_readonly_value_region iw scope expected facts types region).
Proof.
  destruct (readonly_regionb region) eqn:Eread;[|exact None].
  destruct (certify_contextual_value_tree iw scope instruction_checker expected facts types region) as [tree|];[|exact None].
  exact (Some {|readonly_value_tree:=tree;readonly_value_effect:=Eread|}).
Defined.
Definition readonly_value_budget iw scope expected facts types region
  (checked:checked_readonly_value_region iw scope expected facts types region) :=
  contextual_value_region_admission_budget _ _ _ _ _ _
    (contextual_value_tree_admission _ _ _ _ _ _ (readonly_value_tree _ _ _ _ _ _ checked)).
Theorem readonly_value_region_total : forall iw scope expected facts types region
  (checked:checked_readonly_value_region iw scope expected facts types region) cfg context base env memory fuel,
  scope context -> check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory -> (N.to_nat (readonly_value_budget _ _ _ _ _ _ checked)<=fuel)%nat ->
  exists values,eval_region_in_context fuel iw cfg context expected types region env memory=Returned (values,memory) /\
    Forall2 (defined_runtime_value iw) types values.
Proof.
  intros iw scope expected facts types region checked cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  destruct (contextual_value_region_admission_total _ _ _ _ _ _
    (contextual_value_tree_admission _ _ _ _ _ _ (readonly_value_tree _ _ _ _ _ _ checked)) cfg context base env memory fuel
    Hscope Hcontext Henv Hmemory Hfuel) as [values [final [Efinal [Hvalues Hfinal]]]].
  pose proof (readonly_region_memory _ _ _ _ _ _ _ _ _ _ _ (readonly_value_effect _ _ _ _ _ _ checked) Efinal) as Ekeep.
  subst final;exists values;auto.
Qed.
