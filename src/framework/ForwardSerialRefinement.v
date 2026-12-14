(** * Lift forward complete-execution transformations to serial source stages.
    Source admission supplies a complete reference execution. Determinism
    identifies its transformed result with every complete candidate result. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  ThreadStep ThreadCorrespondence NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch LaunchRefinement.
Import ListNotations.

Theorem forward_complete_serial_stages_refine : forall target first second selector schema
  (before:checked_serial_source target first selector schema) (after:checked_serial_source target second selector schema),
  source_stage_parameters _ _ _ _ (SerialSourceStage before)=source_stage_parameters _ _ _ _ (SerialSourceStage after) ->
  (forall values entries arguments fuel final,
    input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (source_stage_parameters _ _ _ _ (SerialSourceStage before))) schema values entries ->
    attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage before)) values=Returned arguments ->
    eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
      (source_stage_body _ _ _ _ (SerialSourceStage before)) (argument_environment arguments) (listed_memory entries)=Returned ([],final) ->
    exists candidate_fuel,eval_region_in_context candidate_fuel (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
      (source_stage_body _ _ _ _ (SerialSourceStage after)) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) ->
  source_stage_refines _ _ _ _ _ (SerialSourceStage before) (SerialSourceStage after).
Proof.
  intros target first second selector schema before after Eparameters Hforward.
  apply complete_serial_stages_refine;[exact Eparameters|].
  intros values entries arguments fuel actual Hcontract Earguments Eactual.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before))
    as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hrest]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
    _ _ _ _ Hcontract Earguments (serial_execution_context_checked _ Hlaunch)) as [reference [Ereference Hextension]].
  destruct (Hforward _ _ _ _ _ Hcontract Earguments Ereference) as [candidate_fuel Ecandidate].
  assert (Efinal:reference=actual).
  { eapply completed_thread_execution_unique with
      (control:=initial_thread_control (source_stage_body _ _ _ _ (SerialSourceStage after)) (argument_environment arguments))
      (memory:=listed_memory entries);
      eapply eval_region_thread_execution;[exact Ecandidate|reflexivity|exact Eactual|reflexivity]. }
  exists (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))),reference.
  split;[exact Ereference|subst actual;apply byte_memory_equiv_refl].
Qed.
