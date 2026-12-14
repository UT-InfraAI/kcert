(** * Universal caller initialization and residual safety.
    Preparation supplies the source tree and a complete-launch constructor.
    The caller contract supplies allocation and argument evidence. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace
  Progress MemoryTotality CollectiveRank PhaseAdmission CompactParticipants FixedViews Invocation NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractInitialization contextual.ContextualAdmission contextual.ContextualSourceAdmission contextual.ContextualCollectiveAdmission contextual.ContextualValueSourceAdmission contextual.ContextualValueCollectiveAdmission memory.GlobalMemoryContext base.LaunchInitialization mapping.RectangularLaunchGroups contextual.ContextualPurePrefixFacts admission.ArgumentAdmission admission.MappedCollectiveAdmission.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass MappedSourceInitialization.
From Kcert.Forms.loop_output_fold_tiled Require Import Preparation Refinement.
Import ListNotations.
Theorem prepared_tiled_output_fold_initialized : forall target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true -> exists invocation arguments,
    prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
      (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation /\
    attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (tiled_output_fold_next_contract _ _ _ _ _ _ prepared)))
      values=Returned arguments /\
    prepared_initial invocation=initial_launch_state (baseline_settings target (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared))
      (baseline_barriers (selected_contract target))
      (materialize_participants (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared) CompleteLaunchParticipants)
      (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (tiled_output_fold_next_contract _ _ _ _ _ _ prepared))))
      (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema checked parameters prepared values entries Hi Hglobals.
  rewrite (tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Hi.
  exact (mapped_source_prepared _ _ _ _ (tiled_output_fold_next_contract _ _ _ _ _ _ prepared) _ _
    (tiled_output_fold_kernel_checked _ _ _ _ _ _ prepared) (tiled_output_fold_initialization _ _ _ _ _ _ prepared) _ _ Hi Hglobals).
Qed.
Theorem prepared_tiled_output_fold_initial_admitted : forall target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  contextual_value_collective_admitted (launch_context_scope (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared))
    (listed_memory entries) (prepared_initial invocation).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  destruct (prepared_tiled_output_fold_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [reference [arguments [Ereference [Earguments Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference;rewrite Einitial.
  eapply contextual_value_complete_caller_launch_admitted;[exact (tiled_output_fold_thread_execution _ _ _ _ _ _ prepared)| | | | |exact Earguments].
  - exact (tiled_output_fold_launch_checked _ _ _ _ _ _ prepared).
  - destruct (launch_kernel_check_sound _ _ _ (tiled_output_fold_kernel_checked _ _ _ _ _ _ prepared))
      as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hfixed _]]]]]]]]]];exact Hfixed.
  - destruct (launch_kernel_check_sound _ _ _ (tiled_output_fold_kernel_checked _ _ _ _ _ _ prepared))
      as [_ [_ [_ [Hidentity _]]]];exact Hidentity.
  - rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
Qed.
Theorem prepared_tiled_output_fold_collective_invariant : forall target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  forall state,reachable_collective (prepared_initial invocation) state ->
    contextual_value_collective_admitted (launch_context_scope (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared)) (listed_memory entries) state.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep state Hr.
  eapply contextual_value_collective_reachable;[eapply prepared_tiled_output_fold_initial_admitted;eassumption|exact Hr].
Qed.
Theorem prepared_tiled_output_fold_collective_complete : forall target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  exists schedule final events,run_trace schedule (prepared_initial invocation)=Returned (final,events) /\ collective_finished final /\
    memory_initialized_extension (listed_memory entries) (collective_memory final) /\ state_layouts_valid final /\
    (length schedule<=collective_variant (prepared_initial invocation))%nat.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  eapply contextual_value_collective_complete;eapply prepared_tiled_output_fold_initial_admitted;eassumption.
Qed.
Theorem prepared_tiled_output_fold_canonical_refinement : forall target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation arguments context fuel final,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage checked)) values=Returned arguments ->
  check_execution_context (source_contract_index target) context=Returned tt ->
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target) context ReturnExit []
    (checked_body _ _ _ _ (SerialSourceStage checked)) (argument_environment arguments) (listed_memory entries)=Returned ([],final) ->
  exists schedule events next,run_trace schedule (prepared_initial invocation)=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation arguments context fuel final Hi Hglobals Ep Earguments Hcontext Esource.
  destruct (prepared_tiled_output_fold_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [reference [attached [Ereference [Eattached Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Eattached.
  rewrite Earguments in Eattached;inversion Eattached;subst attached.
  destruct (launch_kernel_check_sound _ _ _ (tiled_output_fold_kernel_checked _ _ _ _ _ _ prepared))
    as [_ [_ [_ [Hidentity [_ [_ [_ [_ [_ [Hfixed _]]]]]]]]]].
  rewrite Einitial.
  eapply checked_tiled_output_fold_caller_mapping_complete with (checked:=tiled_output_fold_decoded_checked _ _ _ _ _ _ prepared)
    (settings:=baseline_settings target (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared)) (P:=descriptor_injective)
    (parameters:=checked_parameters _ _ _ _ (SerialSourceStage checked)) (schema:=schema)
    (values:=values) (entries:=entries) (arguments:=arguments)
    (source_context:=context) (fuel:=fuel).
  - exact (tiled_output_fold_source_bounds_checked _ _ _ _ _ _ prepared).
  - reflexivity.
  - exact (tiled_output_fold_launch_checked _ _ _ _ _ _ prepared).
  - exact Hcontext.
  - exact (tiled_output_fold_caller_identities_checked _ _ _ _ _ _ prepared).
  - exact (proj1 (proj2 (proj2 (tiled_output_fold_geometry_checked _ _ _ _ _ _ prepared)))).
  - exact (proj1 (proj2 (proj2 (proj2 (tiled_output_fold_geometry_checked _ _ _ _ _ _ prepared))))).
  - intros physical Hphysical.
    destruct (check_bound_launch_context_sound _ _ _ Hphysical) as [Hshape Hvalid].
    destruct (contextual_pure_prefix_total _ _ _ _ (tiled_output_fold_prefix_execution _ _ _ _ _ _ prepared)
      (source_contract_memory target) (PhysicalContext (baseline_launch (selected_contract target)) physical)
      (listed_memory entries) (argument_environment arguments)
      ltac:(exists (baseline_launch (selected_contract target)),physical;split;[reflexivity|exact Hshape])
      ltac:(eapply bound_context_execution;exact Hphysical)
      ltac:(eapply generated_argument_environment with (parameters:=decoded_function_parameters (contract_decoded_kernel _ _ _ _ (tiled_output_fold_next_contract _ _ _ _ _ _ prepared)));[rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Hi|
        rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Earguments|
        exact (contextual_value_facts_generated _ _ _ _ _ _ (tiled_output_fold_thread_execution _ _ _ _ _ _ prepared))]))
      as [local [Elocal Hlocal]].
    exists local;exact Elocal.
  - exact Hi.
  - exact Earguments.
  - eapply caller_memory_global_domains;exact Hglobals.
  - unfold control_views,initial_thread_control;split;[exact Hfixed|];split;[|exact I].
    eapply contract_argument_environment_injective;[exact Hi| |exact Earguments].
    rewrite (tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Hidentity.
  - reflexivity.
  - reflexivity.
  - exact Esource.
Qed.
