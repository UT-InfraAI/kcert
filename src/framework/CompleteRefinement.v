(** * Lift complete region observations to actual modeled program refinement.
    Budgets and intermediate SSA values may differ. Both programs still require
    universal admission. The serial bridge does not admit parallel launches. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments
  LaunchContext NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract SourceRefinement BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission base.ScalarEffects.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SerialRefinement.
Import ListNotations.
Open Scope Z_scope.

Definition serial_complete_region_refinement target parameters schema first second : Prop :=
  forall values entries arguments fuel actual,
    input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd parameters) schema values entries ->
    attach_arguments parameters values=Returned arguments ->
    eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
      second (argument_environment arguments) (listed_memory entries)=Returned ([],actual) ->
    exists source_fuel reference,
      eval_region_in_context source_fuel (source_contract_index target) (source_contract_memory target)
        (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
        first (argument_environment arguments) (listed_memory entries)=Returned ([],reference) /\
      byte_memory_equiv (caller_result (serial_input values entries) reference)
        (caller_result (serial_input values entries) actual).

Theorem complete_serial_sources_refine : forall target first second selector schema
  (before:checked_serial_source target first selector schema) (after:checked_serial_source target second selector schema)
  first_digest first_receipt
  (first_request:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))) first_digest first_receipt=true)
  next_digest next_receipt
  (next_request:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after))) next_digest next_receipt=true),
  decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))=
    decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)) ->
  serial_complete_region_refinement target
    (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))) schema
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))))
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)))) ->
  program_refines exact_source_observation (serial_source_contract _ _ _ _ before)
    (serial_modeled_program _ _ _ _ before first_digest first_receipt)
    (serial_modeled_program _ _ _ _ after next_digest next_receipt).
Proof.
  intros target first second selector schema before after first_digest first_receipt first_request
    next_digest next_receipt next_request Eparameters Hregions input memory Hi Hout.
  destruct Hi as [values [entries [Einput [Hcontract Hglobals]]]];subst input.
  assert (Hafter:decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)) schema
    (serial_input values entries)).
  { unfold decoded_input_contract in *;rewrite <-Eparameters;exact Hcontract. }
  destruct (serial_source_prepared _ _ _ _ after _ _ _ _ Hafter Hglobals next_request)
    as [prepared [arguments [Ep [Earguments Einitial]]]].
  assert (Ebefore:attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)))
    values=Returned arguments) by (rewrite Eparameters;exact Earguments).
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ after))
    as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hi]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after))
    _ _ _ _ Hafter Earguments (serial_execution_context_checked _ Hlaunch)) as [actual [Eactual Hextension]].
  destruct (Hregions values entries arguments _ actual Hcontract Ebefore Eactual)
    as [source_fuel [reference [Ereference Hobservations]]].
  pose proof (serial_program_outcome_matches_evaluation _ _ _ _ after _ _ next_request _ _ _ _ _ _
    Hafter Hglobals Earguments Eactual Hout) as Hcandidate.
  pose (family:=serial_program_family _ _ _ _ before _ _ first_request).
  destruct (program_outcome_exists _ _ family (serial_input values entries)
    ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [source_memory Hsource].
  pose proof (serial_program_outcome_matches_evaluation _ _ _ _ before _ _ first_request _ _ _ _ _ _
    Hcontract Hglobals Ebefore Ereference Hsource) as Hsource_memory.
  apply exact_source_observed_result;eapply program_outcome_stable;[|exact Hsource].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Hsource_memory|].
  eapply byte_memory_equiv_trans;[exact Hobservations|exact Hcandidate].
Qed.

Theorem scalar_sequences_complete_refine : forall target first selector schema
  (before:checked_serial_source target first selector schema) second,
  scalar_return_sequence_check (decoded_body (decoded_function_region
    (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))))=true ->
  scalar_return_sequence_check second=true ->
  serial_complete_region_refinement target
    (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))) schema
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)))) second.
Proof.
  intros target first selector schema before second Hfirst Hsecond values entries arguments fuel actual Hi Earguments Eactual.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before))
    as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hrest]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
    _ _ _ _ Hi Earguments (serial_execution_context_checked _ Hlaunch)) as [reference [Ereference Hextension]].
  pose proof (completed_scalar_sequence_memory _ _ _ _ _ _ _ _ Hfirst Ereference) as Efirst.
  pose proof (completed_scalar_sequence_memory _ _ _ _ _ _ _ _ Hsecond Eactual) as Esecond.
  exists (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))),reference.
  split;[exact Ereference|rewrite Efirst,Esecond;apply byte_memory_equiv_refl].
Qed.
