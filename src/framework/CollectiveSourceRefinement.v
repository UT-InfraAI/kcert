(** * Lift complete execution correspondence to admitted collective source stages.
    Existing confluence compares every complete candidate schedule. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace
  Progress PhaseAdmission OperationalConfluence NormalizedInvocation SourceInitialization SerialInvocation BlockCommutation Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource SourceRefinement.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch LaunchRefinement.
Import ListNotations.

Definition serial_collective_evaluation_correspondence target first second selector schema
    (before:checked_serial_source target first selector schema) (after:admitted_launch_source target second selector schema) :=
  forall values entries arguments fuel reference prepared,
  decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)) schema (serial_input values entries) ->
  caller_globalsb entries=true ->
  attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))) values=Returned arguments ->
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))))
    (argument_environment arguments) (listed_memory entries)=Returned ([],reference) ->
  source_stage_prepare _ _ _ _ (LaunchedSourceStage after) (serial_input values entries)=Returned prepared ->
  exists schedule final events,run_trace schedule (prepared_initial prepared)=Returned (final,events) /\ collective_finished final /\
    byte_memory_equiv (caller_result (serial_input values entries) reference) (program_result_memory (serial_input values entries) final).

Theorem complete_collective_stage_refines : forall target first second selector schema
    (before:checked_serial_source target first selector schema) (after:admitted_launch_source target second selector schema),
  source_stage_parameters _ _ _ _ (SerialSourceStage before)=source_stage_parameters _ _ _ _ (LaunchedSourceStage after) ->
  serial_collective_evaluation_correspondence _ _ _ _ _ before after ->
  source_stage_refines _ _ _ _ _ (SerialSourceStage before) (LaunchedSourceStage after).
Proof.
  intros target first second selector schema before after Eparameters Hcorrespondence input memory Hi Hout.
  assert (Hafter:source_stage_callers _ _ _ _ (LaunchedSourceStage after) input) by
    (apply (proj1 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage before) (LaunchedSourceStage after) Eparameters input));exact Hi).
  destruct Hi as [values [entries [Einput [Hcontract Hglobals]]]];subst input.
  destruct Hout as [prepared [schedule [actual [events [Eprepare [Erun [Hfinished Hresult]]]]]]].
  destruct (serial_source_prepared_unbound _ _ _ _ before _ _ Hcontract Hglobals)
    as [original [arguments [Eoriginal [Earguments Eoriginal_state]]]].
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before))
    as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hrest]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
    _ _ _ _ Hcontract Earguments (serial_execution_context_checked _ Hlaunch)) as [reference [Ereference Hextension]].
  destruct (Hcorrespondence values entries arguments _ reference prepared Hcontract Hglobals Earguments Ereference Eprepare)
    as [canonical_schedule [canonical [canonical_events [Ecanonical [Hcanonical Hobservations]]]]].
  pose (certificate:=source_stage_certificate _ _ _ _ (LaunchedSourceStage after) (serial_input values entries) prepared Hafter Eprepare).
  pose proof (admitted_maximal_runs_equivalent (prepared_initial prepared) (phase_operational _ certificate)
    canonical_schedule schedule canonical actual canonical_events events
    (finished_execution_maximal _ _ _ _ Ecanonical Hcanonical) (finished_execution_maximal _ _ _ _ Erun Hfinished)) as Hequivalent.
  pose proof (retire_invocation_equiv _ _ [] Hequivalent) as [_ [_ [_ [Hmemory Hpublications]]]].
  pose proof (caller_result_equiv (serial_input values entries) _ _ Hmemory) as Hcaller.
  assert (Hcandidate:byte_memory_equiv (caller_result (serial_input values entries) reference) memory).
  { eapply byte_memory_equiv_trans;[exact Hobservations|];eapply byte_memory_equiv_trans;[exact Hcaller|exact Hresult]. }
  destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage before) (serial_input values entries)
    ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [source_memory Hsource].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ before _ _ _ _ _ _
    Hcontract Hglobals Earguments Ereference Hsource) as Hsource_memory.
  eapply source_stage_outcome_stable;[|exact Hsource].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Hsource_memory|exact Hcandidate].
Qed.

(** A pass can connect two admitted launches through one reference memory.
    Both witnesses are actual complete executions in the existing machine.
    Candidate confluence then covers every complete candidate schedule. *)
Definition collective_common_reference_correspondence target first second selector schema
    (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema) :=
  forall input original candidate,
    source_stage_callers _ _ _ _ before input ->
    source_stage_prepare _ _ _ _ before input=Returned original ->
    source_stage_prepare _ _ _ _ after input=Returned candidate ->
    exists first_schedule first_final first_events second_schedule second_final second_events reference,
      run_trace first_schedule (prepared_initial original)=Returned (first_final,first_events) /\
      collective_finished first_final /\
      run_trace second_schedule (prepared_initial candidate)=Returned (second_final,second_events) /\
      collective_finished second_final /\
      byte_memory_equiv reference (program_result_memory input first_final) /\
      byte_memory_equiv reference (program_result_memory input second_final).

Theorem complete_collective_stages_refine : forall target first second selector schema
    (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema),
  source_stage_parameters _ _ _ _ before=source_stage_parameters _ _ _ _ after ->
  collective_common_reference_correspondence _ _ _ _ _ before after ->
  source_stage_refines _ _ _ _ _ before after.
Proof.
  intros target first second selector schema before after Eparameters Hcorrespondence input memory Hi Hout.
  assert (Hafter:source_stage_callers _ _ _ _ after input).
  { apply (proj1 (source_stage_same_signature _ _ _ _ _ before after Eparameters input));exact Hi. }
  destruct (source_stage_initialization _ _ _ _ before input Hi) as [original Eoriginal].
  destruct Hout as [candidate [schedule [actual [events [Ecandidate [Erun [Hfinished Hresult]]]]]]].
  destruct (Hcorrespondence input original candidate Hi Eoriginal Ecandidate)
    as [first_schedule [first_final [first_events [second_schedule [second_final [second_events [reference
      [Efirst [Hfirst [Esecond [Hsecond [Hreference_first Hreference_second]]]]]]]]]]]].
  pose (certificate:=source_stage_certificate _ _ _ _ after input candidate Hafter Ecandidate).
  pose proof (admitted_maximal_runs_equivalent (prepared_initial candidate) (phase_operational _ certificate)
    second_schedule schedule second_final actual second_events events
    (finished_execution_maximal _ _ _ _ Esecond Hsecond) (finished_execution_maximal _ _ _ _ Erun Hfinished)) as Hequivalent.
  pose proof (retire_invocation_equiv _ _ (input_instances input) Hequivalent) as [_ [_ [_ [Hmemory Hpublications]]]].
  pose proof (caller_result_equiv input _ _ Hmemory) as Hcaller.
  exists original,first_schedule,first_final,first_events;split;[exact Eoriginal|];split;[exact Efirst|];split;[exact Hfirst|].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Hreference_first|].
  eapply byte_memory_equiv_trans;[exact Hreference_second|].
  eapply byte_memory_equiv_trans;[exact Hcaller|exact Hresult].
Qed.
