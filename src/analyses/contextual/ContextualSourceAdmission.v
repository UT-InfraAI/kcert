(** * Source-bound nested mapped execution certificates.
    Caller facts and the decoded region supply all data for the checker. The
    certificate applies to each participant in the bound launch. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments MemoryTotality MemoryFraming
  LaunchContext ThreadStep ThreadCorrespondence CompactParticipants.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission contextual.ContextualAdmission contextual.ContextualAdmissionTree contextual.ContextualControlAdmission.
Import ListNotations.

Record checked_contextual_mapped_execution iw cfg schema parameters body shape := {
  contextual_initial_facts:admission_facts;
  contextual_facts_generated:derive_parameter_facts iw cfg schema 0 parameters=Some contextual_initial_facts;
  contextual_body_admitted:contextual_region_admission iw (launch_context_scope shape) ReturnExit contextual_initial_facts body;
}.
Definition certify_contextual_mapped_execution iw cfg schema parameters body shape :
  option (checked_contextual_mapped_execution iw cfg schema parameters body shape).
Proof.
  destruct (derive_parameter_facts iw cfg schema 0 parameters) as [facts|] eqn:E;[|exact None].
  destruct (certify_contextual_mapped_region iw shape ReturnExit facts body) as [checked|];[|exact None].
  exact (Some {|contextual_initial_facts:=facts;contextual_facts_generated:=E;contextual_body_admitted:=checked|}).
Defined.
Theorem contextual_mapped_source_execution_total : forall iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_execution iw cfg schema parameters body shape) limits context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  exists final,eval_region_in_context
    (N.to_nat (contextual_region_budget _ _ _ _ _ (contextual_body_admitted _ _ _ _ _ _ checked))) iw cfg
    (PhysicalContext limits context) ReturnExit [] body (argument_environment arguments) (listed_memory entries)=Returned ([],final) /\
    memory_initialized_extension (listed_memory entries) final /\ readonly_memory_frame (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body shape checked limits context values entries arguments Hi Earguments Hcontext Hshape.
  destruct (contextual_region_total _ _ _ _ _ (contextual_body_admitted _ _ _ _ _ _ checked)
    cfg (PhysicalContext limits context) (listed_memory entries) (argument_environment arguments) (listed_memory entries)
    (N.to_nat (contextual_region_budget _ _ _ _ _ (contextual_body_admitted _ _ _ _ _ _ checked)))
    ltac:(exists limits,context;auto) Hcontext
    ltac:(eapply generated_argument_environment;[exact Hi|exact Earguments|apply contextual_facts_generated])
    (memory_initialized_extension_refl _) (Nat.le_refl _)) as [final [Efinal Hfinal]].
  exists final;split;[exact Efinal|];split;[exact Hfinal|].
  eapply region_readonly_frame;[apply readonly_memory_frame_refl|exact Efinal].
Qed.
Theorem contextual_mapped_source_participant_complete : forall iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_execution iw cfg schema parameters body shape) limits context ordinal values entries arguments,
  participant_at shape CompleteLaunchParticipants ordinal=Some context ->
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  exists final,thread_execution iw cfg (PhysicalContext limits context)
    (initial_thread_control body (argument_environment arguments)) (listed_memory entries) ThreadFinished final /\
    memory_initialized_extension (listed_memory entries) final /\ readonly_memory_frame (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body shape checked limits context ordinal values entries arguments Hparticipant Hi Earguments Hcontext.
  assert (Hshape:context_launch context=shape).
  { unfold participant_at,participant_count in Hparticipant;destruct (_ && _)%bool;[|discriminate].
    inversion Hparticipant;reflexivity. }
  destruct (contextual_mapped_source_execution_total _ _ _ _ _ _ checked _ _ _ _ _ Hi Earguments Hcontext Hshape)
    as [final [Efinal Hfinal]].
  exists final;split;[eapply eval_region_thread_execution;[exact Efinal|reflexivity]|exact Hfinal].
Qed.

(** The structural certificate supplies residual evidence during interleaving.
    The semantic view preserves the existing source-execution API. *)
Record checked_contextual_mapped_tree iw cfg schema parameters body shape := {
  contextual_tree_initial_facts:admission_facts;
  contextual_tree_facts_generated:derive_parameter_facts iw cfg schema 0 parameters=Some contextual_tree_initial_facts;
  contextual_tree_body:contextual_admission_tree iw (launch_context_scope shape) ReturnExit contextual_tree_initial_facts body;
}.
Definition contextual_tree_execution_as_semantic iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_tree iw cfg schema parameters body shape) :
  checked_contextual_mapped_execution iw cfg schema parameters body shape :=
  {|contextual_initial_facts:=contextual_tree_initial_facts _ _ _ _ _ _ checked;
    contextual_facts_generated:=contextual_tree_facts_generated _ _ _ _ _ _ checked;
    contextual_body_admitted:=contextual_tree_admission _ _ _ _ _ (contextual_tree_body _ _ _ _ _ _ checked)|}.
Definition certify_contextual_mapped_execution_tree iw cfg schema parameters body shape :
  option (checked_contextual_mapped_tree iw cfg schema parameters body shape).
Proof.
  destruct (derive_parameter_facts iw cfg schema 0 parameters) as [facts|] eqn:E;[|exact None].
  destruct (certify_contextual_mapped_tree iw shape ReturnExit facts body) as [tree|];[|exact None].
  exact (Some {|contextual_tree_initial_facts:=facts;contextual_tree_facts_generated:=E;contextual_tree_body:=tree|}).
Defined.
Theorem contextual_caller_initial_control_admitted : forall iw cfg schema parameters body shape
  (checked:checked_contextual_mapped_tree iw cfg schema parameters body shape) limits context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  contextual_control_admitted iw (launch_context_scope shape) cfg (PhysicalContext limits context) (listed_memory entries)
    (initial_thread_control body (argument_environment arguments)).
Proof.
  intros iw cfg schema parameters body shape checked limits context values entries arguments Hi Earguments.
  eapply contextual_initial_control_admitted with (facts:=contextual_tree_initial_facts _ _ _ _ _ _ checked).
  - exact (contextual_tree_body _ _ _ _ _ _ checked).
  - eapply generated_argument_environment;[exact Hi|exact Earguments|exact (contextual_tree_facts_generated _ _ _ _ _ _ checked)].
Qed.
