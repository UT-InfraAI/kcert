(** * Individual external obligations for scalar floating-point native acceptance
    Execution relations are supplied independently. None is defined by the
    source evaluator. Metadata checks do not prove semantic preservation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Visibility Resources.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding FiniteMemory Interleaving Barrier AccessEvents Trace Progress
  StaticAttributions AttributedInvocation MemoryEquivalence.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource FloatingSource FloatingObservation.
From Kcert.Spec.machine Require Import FloatingExecution.
From Kcert.Spec.acceptance Require Import BaselineContracts.
Import ListNotations.
Open Scope string_scope.
Definition modeled_floating_outcome target source selector dynamic digest receipt order slots input output : Prop :=
  exists prepared final events,
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared /\
    numerical_maximal (prepared_initial prepared) final events /\
    floating_memory_observation order (slots input) (numerical_caller_observe input final) output.
Record floating_external_contracts target source selector dynamic digest receipt order slots contract pipeline
  (raw serialized wrapped:logical_external_execution) (backend binary device:native_external_execution)
  (normalizer:string->option normalized_module) (abi_bound:normalized_invocation_input->native_call->Prop)
  (device_trace:string->native_call->byte_memory->byte_memory->list machine_event->Prop)
  (device_behavior:byte_memory->list machine_event->Prop) (inspected_binary:string->binary_resources->Prop) := {
  floating_external_resource_inspection:inspected_binary digest (receipt_usage receipt);
  floating_external_parser_snapshot:normalizer (pipeline_source_digest pipeline)=Some source;
  floating_external_parser_normalizer:forall input output,contract input ->
    normalizer (pipeline_source_digest pipeline)=Some source ->
    raw (pipeline_source_digest pipeline) selector input output -> modeled_floating_outcome target source selector dynamic digest receipt order slots input output;
  floating_external_serializer:forall input output,contract input ->
    serialized (pipeline_serialized_digest pipeline) selector input output -> raw (pipeline_source_digest pipeline) selector input output;
  floating_external_wrapper:forall input output,contract input ->
    wrapped (pipeline_wrapper_digest pipeline) selector input output -> serialized (pipeline_serialized_digest pipeline) selector input output;
  floating_external_abi_allocation:forall input call output,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    backend (pipeline_backend_digest pipeline) call (listed_memory (input_caller input)) output ->
    wrapped (pipeline_wrapper_digest pipeline) selector input (caller_result input output);
  floating_external_compiler:forall input call output,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    binary digest call (listed_memory (input_caller input)) output -> backend (pipeline_backend_digest pipeline) call (listed_memory (input_caller input)) output;
  floating_external_device_trace:forall input call output,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    device digest call (listed_memory (input_caller input)) output -> exists trace,
      device_trace digest call (listed_memory (input_caller input)) output trace;
  floating_external_device_behavior:forall input call output trace,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    device_trace digest call (listed_memory (input_caller input)) output trace -> device_behavior (listed_memory (prepared_entries input)) trace;
  floating_external_visibility:visibility_conforms (baseline_visibility (selected_contract target)) device_behavior;
  floating_external_device_instructions:forall input call output trace,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    device_trace digest call (listed_memory (input_caller input)) output trace ->
    inspected_binary digest (receipt_usage receipt) ->
    (exists sources,admitted_visibility (baseline_visibility (selected_contract target)) (listed_memory (prepared_entries input)) trace sources) ->
    binary digest call (listed_memory (input_caller input)) output;
}.
Theorem floating_external_pipeline_refines_model : forall target source selector dynamic digest receipt order slots contract pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:floating_external_contracts target source selector dynamic digest receipt order slots contract pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary)
  input call output,
  contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  device digest call (listed_memory (input_caller input)) output ->
  modeled_floating_outcome target source selector dynamic digest receipt order slots input (caller_result input output).
Proof.
  intros target source selector dynamic digest receipt order slots contract pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary obligations input call output Hinput Hbound Habi Hdevice.
  destruct (floating_external_device_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hdevice) as [trace Htrace].
  pose proof (floating_external_device_behavior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ _ Hinput Hbound Habi Htrace) as Hbehavior.
  destruct (floating_external_visibility _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hbehavior) as [sources Hvisibility].
  pose proof (floating_external_device_instructions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ _ Hinput Hbound Habi Htrace (floating_external_resource_inspection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations) (ex_intro _ sources Hvisibility)) as Hbinary.
  pose proof (floating_external_compiler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hbinary) as Hbackend.
  pose proof (floating_external_abi_allocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hbackend) as Hwrapped.
  pose proof (floating_external_wrapper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hinput Hwrapped) as Hserialized.
  pose proof (floating_external_serializer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hinput Hserialized) as Hraw.
  exact (floating_external_parser_normalizer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hinput
    (floating_external_parser_snapshot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations) Hraw).
Qed.
Theorem floating_native_acceptance : forall target source selector dynamic digest receipt problem
  (family:admitted_floating_source_family target source selector dynamic digest receipt problem)
  pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:floating_external_contracts target source selector dynamic digest receipt (floating_problem_order problem) (floating_problem_slots problem) (floating_problem_contract problem) pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary),
  canonical_source_refinement target source selector dynamic digest receipt (floating_reference_problem problem) ->
  forall input call output,floating_problem_contract problem input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  device digest call (listed_memory (input_caller input)) output -> floating_problem_spec problem input (caller_result input output).
Proof.
  intros target source selector dynamic digest receipt problem family pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary obligations Href input call output Hinput Hbound Habi Hdevice.
  destruct (floating_external_pipeline_refines_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hdevice)
    as [prepared [final [events [Hprepare [Hrun Heq]]]]].
  pose proof (floating_family_all_results_match _ _ _ _ _ _ _ family Href _ _ _ _ Hinput Hprepare Hrun) as Hresult.
  eapply floating_problem_stable;[exact Heq|exact (proj2 Hresult)].
Qed.
Theorem floating_native_fair_acceptance : forall (Run:Type) target source selector dynamic digest receipt problem
  (family:admitted_floating_source_family target source selector dynamic digest receipt problem)
  pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:floating_external_contracts target source selector dynamic digest receipt (floating_problem_order problem) (floating_problem_slots problem) (floating_problem_contract problem) pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary)
  (runs:string->native_call->byte_memory->Run->Prop) fair finishes,
  canonical_source_refinement target source selector dynamic digest receipt (floating_reference_problem problem) ->
  physical_progress_contract selector dynamic digest (floating_problem_contract problem) abi_bound runs fair finishes device ->
  forall input call run,floating_problem_contract problem input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  runs digest call (listed_memory (input_caller input)) run -> fair run -> exists output,
    finishes run output /\ floating_problem_spec problem input (caller_result input output).
Proof.
  intros Run target source selector dynamic digest receipt problem family pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary obligations runs fair finishes Href Hprogress input call run Hinput Hbound Habi Hrun Hfair.
  destruct (Hprogress _ _ _ Hinput Hbound Habi Hrun Hfair) as [output [Hfinished Hdevice]].
  exists output;split;[exact Hfinished|].
  exact (floating_native_acceptance _ _ _ _ _ _ _ family _ _ _ _ _ _ _ _ _ _ _ _ obligations Href _ _ _ Hinput Hbound Habi Hdevice).
Qed.
