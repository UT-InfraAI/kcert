(** * Caller-bound admission for mapped programs with typed scalar folds.
    Parameter facts come from the contract. Launch scope applies to each
    compact participant. These certificates establish local and residual
    completion; a transformation must also prove independence and refinement. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments MemoryTotality MemoryFraming LaunchContext ThreadStep
  ThreadCorrespondence CompactParticipants.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission contextual.ContextualAdmission contextual.ContextualSourceAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValueControlAdmission.
Import ListNotations.

Record checked_contextual_mapped_value_tree iw cfg schema parameters body shape := {
  contextual_value_initial_facts:admission_facts;
  contextual_value_facts_generated:derive_parameter_facts iw cfg schema 0 parameters=Some contextual_value_initial_facts;
  contextual_value_body:contextual_value_tree iw (launch_context_scope shape) ReturnExit contextual_value_initial_facts [] body;
}.
Definition certify_contextual_mapped_value_execution iw cfg schema parameters body shape :
  option (checked_contextual_mapped_value_tree iw cfg schema parameters body shape).
Proof.
  destruct (derive_parameter_facts iw cfg schema 0 parameters) as [facts|] eqn:E;[|exact None].
  destruct (certify_contextual_mapped_value_tree iw shape ReturnExit facts [] body) as [tree|];[|exact None].
  exact (Some {|contextual_value_initial_facts:=facts;contextual_value_facts_generated:=E;contextual_value_body:=tree|}).
Defined.
Definition contextual_value_execution_as_semantic iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_value_tree iw cfg schema parameters body shape) :
  checked_contextual_mapped_execution iw cfg schema parameters body shape :=
  {|contextual_initial_facts:=contextual_value_initial_facts _ _ _ _ _ _ checked;
    contextual_facts_generated:=contextual_value_facts_generated _ _ _ _ _ _ checked;
    contextual_body_admitted:=empty_contextual_value_region _ _ _ _ _
      (contextual_value_tree_admission _ _ _ _ _ _ (contextual_value_body _ _ _ _ _ _ checked))|}.

Theorem contextual_value_caller_initial_control_admitted : forall iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_value_tree iw cfg schema parameters body shape) limits context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  contextual_value_control_admitted iw (launch_context_scope shape) cfg (PhysicalContext limits context) (listed_memory entries)
    (initial_thread_control body (argument_environment arguments)).
Proof.
  intros iw cfg schema parameters body shape checked limits context values entries arguments Hi Earguments.
  eapply contextual_value_initial_control_admitted with (facts:=contextual_value_initial_facts _ _ _ _ _ _ checked).
  - exact (contextual_value_body _ _ _ _ _ _ checked).
  - eapply generated_argument_environment;[exact Hi|exact Earguments|exact (contextual_value_facts_generated _ _ _ _ _ _ checked)].
Qed.
Theorem contextual_value_caller_control_complete : forall iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_value_tree iw cfg schema parameters body shape) limits context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  exists final,thread_execution iw cfg (PhysicalContext limits context)
    (initial_thread_control body (argument_environment arguments)) (listed_memory entries) ThreadFinished final /\
    memory_initialized_extension (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body shape checked limits context values entries arguments Hi Earguments Hcontext Hshape.
  eapply contextual_value_control_total with (scope:=launch_context_scope shape);
    [exists limits,context;auto|exact Hcontext| |apply memory_initialized_extension_refl].
  exact (contextual_value_caller_initial_control_admitted _ _ _ _ _ _ checked _ _ _ _ _ Hi Earguments).
Qed.
Theorem contextual_value_source_participant_complete : forall iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_value_tree iw cfg schema parameters body shape) limits context ordinal values entries arguments,
  participant_at shape CompleteLaunchParticipants ordinal=Some context ->
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  exists final,thread_execution iw cfg (PhysicalContext limits context)
    (initial_thread_control body (argument_environment arguments)) (listed_memory entries) ThreadFinished final /\
    memory_initialized_extension (listed_memory entries) final /\ readonly_memory_frame (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body shape checked limits context ordinal values entries arguments Hparticipant Hi Earguments Hcontext.
  exact (contextual_mapped_source_participant_complete _ _ _ _ _ _
    (contextual_value_execution_as_semantic _ _ _ _ _ _ checked) _ _ _ _ _ _ Hparticipant Hi Earguments Hcontext).
Qed.
