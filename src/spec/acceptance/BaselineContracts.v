(** * Individual external obligations for baseline native acceptance
    Execution relations are supplied independently. None is defined by the
    source evaluator. Metadata checks do not prove semantic preservation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Visibility Resources.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding FiniteMemory Interleaving Barrier AccessEvents Trace Progress
  StaticAttributions AttributedInvocation MemoryEquivalence.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
Import ListNotations.
Open Scope string_scope.
Record native_call := {
  native_entry:string;native_shape:launch_shape;native_dynamic:Z;
  native_argument_bytes:list Z;native_mappings:list allocation_mapping;
}.
Definition mapping_equalb first second := Nat.eqb (mapping_allocation first) (mapping_allocation second) && Z.eqb (mapping_virtual_base first) (mapping_virtual_base second).
Lemma mapping_equalb_spec : forall first second,mapping_equalb first second=true <-> first=second.
Proof. intros [fa fv] [sa sv];unfold mapping_equalb;cbn;rewrite Bool.andb_true_iff,Nat.eqb_eq,Z.eqb_eq;split;[intros [-> ->];reflexivity|intros H;inversion H;auto]. Qed.
Definition native_call_binding_check selector input dynamic call :=
  String.eqb (native_entry call) (selector_function selector) && launch_shape_eqb (native_shape call) (input_shape input) && Z.eqb (native_dynamic call) dynamic &&
  list_equalb mapping_equalb (native_mappings call) (listed_bindings (input_caller input)).
Definition native_call_bound selector input dynamic call : Prop :=
  native_entry call=selector_function selector /\ native_shape call=input_shape input /\ native_dynamic call=dynamic /\
  native_mappings call=listed_bindings (input_caller input).
Theorem native_call_binding_check_spec : forall selector input dynamic call,
  native_call_binding_check selector input dynamic call=true <-> native_call_bound selector input dynamic call.
Proof. intros;unfold native_call_binding_check,native_call_bound;rewrite !Bool.andb_true_iff,String.eqb_eq,launch_shape_eqb_spec,Z.eqb_eq,(list_equalb_spec _ _ mapping_equalb_spec);tauto. Qed.
Definition logical_external_execution := string->kernel_selector->normalized_invocation_input->byte_memory->Prop.
Definition native_external_execution := string->native_call->byte_memory->byte_memory->Prop.
Record external_pipeline := {
  pipeline_source_digest:string;pipeline_serialized_digest:string;pipeline_wrapper_digest:string;pipeline_backend_digest:string;
}.
Definition modeled_kernel_outcome target source selector dynamic digest receipt input output : Prop :=
  exists prepared schedule final events,
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared /\
    maximal_finite_execution (prepared_initial prepared) schedule final events /\
    byte_memory_equiv (caller_result input (collective_memory (retire_invocation final (input_instances input)))) output.
Record baseline_external_contracts target source selector dynamic digest receipt contract pipeline
  (raw serialized wrapped:logical_external_execution) (backend binary device:native_external_execution)
  (normalizer:string->option normalized_module) (abi_bound:normalized_invocation_input->native_call->Prop)
  (device_trace:string->native_call->byte_memory->byte_memory->list machine_event->Prop)
  (device_behavior:byte_memory->list machine_event->Prop) (inspected_binary:string->binary_resources->Prop) := {
  external_resource_inspection:inspected_binary digest (receipt_usage receipt);
  external_parser_snapshot:normalizer (pipeline_source_digest pipeline)=Some source;
  external_parser_normalizer:forall input output,contract input ->
    normalizer (pipeline_source_digest pipeline)=Some source ->
    raw (pipeline_source_digest pipeline) selector input output -> modeled_kernel_outcome target source selector dynamic digest receipt input output;
  external_serializer:forall input output,contract input ->
    serialized (pipeline_serialized_digest pipeline) selector input output -> raw (pipeline_source_digest pipeline) selector input output;
  external_wrapper:forall input output,contract input ->
    wrapped (pipeline_wrapper_digest pipeline) selector input output -> serialized (pipeline_serialized_digest pipeline) selector input output;
  external_abi_allocation:forall input call output,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    backend (pipeline_backend_digest pipeline) call (listed_memory (input_caller input)) output ->
    wrapped (pipeline_wrapper_digest pipeline) selector input (caller_result input output);
  external_compiler:forall input call output,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    binary digest call (listed_memory (input_caller input)) output -> backend (pipeline_backend_digest pipeline) call (listed_memory (input_caller input)) output;
  external_device_trace:forall input call output,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    device digest call (listed_memory (input_caller input)) output -> exists trace,
      device_trace digest call (listed_memory (input_caller input)) output trace;
  external_device_behavior:forall input call output trace,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    device_trace digest call (listed_memory (input_caller input)) output trace -> device_behavior (listed_memory (prepared_entries input)) trace;
  external_visibility:visibility_conforms (baseline_visibility (selected_contract target)) device_behavior;
  external_device_instructions:forall input call output trace,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
    device_trace digest call (listed_memory (input_caller input)) output trace ->
    inspected_binary digest (receipt_usage receipt) ->
    (exists sources,admitted_visibility (baseline_visibility (selected_contract target)) (listed_memory (prepared_entries input)) trace sources) ->
    binary digest call (listed_memory (input_caller input)) output;
}.
Theorem external_pipeline_refines_model : forall target source selector dynamic digest receipt contract pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts target source selector dynamic digest receipt contract pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary)
  input call output,
  contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  device digest call (listed_memory (input_caller input)) output ->
  modeled_kernel_outcome target source selector dynamic digest receipt input (caller_result input output).
Proof.
  intros target source selector dynamic digest receipt contract pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary obligations input call output Hinput Hbound Habi Hdevice.
  destruct (external_device_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hdevice) as [trace Htrace].
  pose proof (external_device_behavior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ _ Hinput Hbound Habi Htrace) as Hbehavior.
  destruct (external_visibility _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hbehavior) as [sources Hvisibility].
  pose proof (external_device_instructions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ _ Hinput Hbound Habi Htrace (external_resource_inspection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations) (ex_intro _ sources Hvisibility)) as Hbinary.
  pose proof (external_compiler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hbinary) as Hbackend.
  pose proof (external_abi_allocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hbackend) as Hwrapped.
  pose proof (external_wrapper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hinput Hwrapped) as Hserialized.
  pose proof (external_serializer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hinput Hserialized) as Hraw.
  exact (external_parser_normalizer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ Hinput
    (external_parser_snapshot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations) Hraw).
Qed.
Theorem baseline_native_acceptance : forall target source selector dynamic digest receipt problem
  (family:admitted_source_family target source selector dynamic digest receipt (problem_input_contract problem))
  pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts target source selector dynamic digest receipt (problem_input_contract problem) pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary),
  canonical_source_refinement target source selector dynamic digest receipt problem ->
  forall input call output,problem_input_contract problem input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  device digest call (listed_memory (input_caller input)) output -> problem_output_spec problem input (caller_result input output).
Proof.
  intros target source selector dynamic digest receipt problem family pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary obligations Href input call output Hinput Hbound Habi Hdevice.
  destruct (external_pipeline_refines_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ Hinput Hbound Habi Hdevice)
    as [prepared [schedule [final [events [Hprepare [Hrun Heq]]]]]].
  pose proof (admitted_family_all_results_match _ _ _ _ _ _ _ family Href _ _ _ _ _ Hinput Hprepare Hrun) as Hresult.
  eapply problem_output_stable;[exact Heq|exact Hresult].
Qed.
Definition physical_progress_contract {Run:Type} selector dynamic digest contract abi_bound
  (runs:string->native_call->byte_memory->Run->Prop) (fair:Run->Prop) (finishes:Run->byte_memory->Prop)
  (device:native_external_execution) : Prop :=
  forall input call run,contract input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  runs digest call (listed_memory (input_caller input)) run -> fair run -> exists output,
    finishes run output /\ device digest call (listed_memory (input_caller input)) output.
Theorem baseline_native_fair_acceptance : forall (Run:Type) target source selector dynamic digest receipt problem
  (family:admitted_source_family target source selector dynamic digest receipt (problem_input_contract problem))
  pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts target source selector dynamic digest receipt (problem_input_contract problem) pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary)
  (runs:string->native_call->byte_memory->Run->Prop) fair finishes,
  canonical_source_refinement target source selector dynamic digest receipt problem ->
  physical_progress_contract selector dynamic digest (problem_input_contract problem) abi_bound runs fair finishes device ->
  forall input call run,problem_input_contract problem input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  runs digest call (listed_memory (input_caller input)) run -> fair run -> exists output,
    finishes run output /\ problem_output_spec problem input (caller_result input output).
Proof.
  intros Run target source selector dynamic digest receipt problem family pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary obligations runs fair finishes Href Hprogress input call run Hinput Hbound Habi Hrun Hfair.
  destruct (Hprogress _ _ _ Hinput Hbound Habi Hrun Hfair) as [output [Hfinished Hdevice]].
  exists output;split;[exact Hfinished|].
  exact (baseline_native_acceptance _ _ _ _ _ _ _ family _ _ _ _ _ _ _ _ _ _ _ _ obligations Href _ _ _ Hinput Hbound Habi Hdevice).
Qed.
