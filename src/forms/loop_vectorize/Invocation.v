(** * Checked candidate preparation initializes every original valid caller.
    Shared mapped admission retains initialized cells and global framing.
    Group independence and complete refinement are proved separately. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep CompactParticipants
  Interleaving Barrier Progress NormalizedInvocation Invocation SourceInitialization FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission base.ContractInitialization base.LaunchInitialization admission.MappedSourceAdmission admission.MappedCollectiveAdmission.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass MappedSourceInitialization.
From Kcert.Forms.loop_vectorize Require Import Preparation.
Import ListNotations.

Theorem prepared_vector_original_initialized : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  exists invocation arguments,
    source_stage_prepare _ _ _ _ checked (serial_input values entries)=Returned invocation /\
    attach_arguments (checked_parameters _ _ _ _ checked) values=Returned arguments /\
    prepared_initial invocation=initial_launch_state
      (baseline_settings target (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))
      (baseline_barriers (selected_contract target))
      (materialize_participants (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)) CompleteLaunchParticipants)
      (checked_body _ _ _ _ checked) (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema checked parameters prepared values entries Hi Hglobals.
  destruct (mapped_source_prepared _ _ _ _ (source_stage_contract_record _ _ _ _ checked)
    (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)) _
    (vector_original_kernel_checked _ _ _ _ _ _ prepared) (vector_original_initialization _ _ _ _ _ _ prepared) _ _ Hi Hglobals)
    as [invocation [arguments [Ep [Ea Estate]]]].
  exists invocation,arguments;split;[|split;[exact Ea|exact Estate]].
  unfold source_stage_prepare;rewrite (vector_plan_equal _ _ _ _ _ _ prepared).
  unfold source_launch_input,source_plan_contexts;rewrite (vector_plan_complete _ _ _ _ _ _ prepared);exact Ep.
Qed.

Theorem prepared_vector_original_invariant : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  source_stage_prepare _ _ _ _ checked (serial_input values entries)=Returned invocation ->
  forall state,reachable_collective (prepared_initial invocation) state -> mapped_collective_admitted (listed_memory entries) state.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep state Hreachable.
  destruct (prepared_vector_original_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [initial [arguments [Einitial [Earguments Estate]]]].
  rewrite Ep in Einitial;inversion Einitial;subst initial.
  apply (mapped_collective_reachable (listed_memory entries) (prepared_initial invocation) state);[|exact Hreachable].
  rewrite Estate;apply (mapped_initial_launch_admitted
    (baseline_settings target (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))
    (baseline_barriers (selected_contract target))
    (materialize_participants (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)) CompleteLaunchParticipants)
    (checked_body _ _ _ _ checked) (argument_environment arguments) (listed_memory entries) schema
    (checked_parameters _ _ _ _ checked) (vector_original_execution _ _ _ _ _ _ prepared)).
  - exact (initialization_contexts_checked _ _ _ _ (vector_original_initialization _ _ _ _ _ _ prepared)).
  - destruct (launch_kernel_check_sound _ _ _ (vector_original_kernel_checked _ _ _ _ _ _ prepared))
      as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hfixed _]]]]]]]]]];exact Hfixed.
  - destruct (launch_kernel_check_sound _ _ _ (vector_original_kernel_checked _ _ _ _ _ _ prepared)) as [_ [_ [_ [Hidentity Hrest]]]].
    eapply contract_argument_environment_injective;[exact Hi|exact Hidentity|exact Earguments].
  - intros context Hcontext;eapply generated_argument_environment;
      [exact Hi|exact Earguments|exact (mapped_facts_generated _ _ _ _ _ _ (vector_original_execution _ _ _ _ _ _ prepared))].
Qed.

Theorem prepared_vector_initialized : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  exists invocation arguments,
    prepare_source_invocation target (vector_next_source _ _ _ _ _ _ prepared) selector
      (source_launch_input (vector_prepared_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation /\
    attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared)))
      values=Returned arguments /\
    prepared_initial invocation=initial_launch_state
      (baseline_settings target (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))
      (baseline_barriers (selected_contract target))
      (materialize_participants (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)) CompleteLaunchParticipants)
      (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared))))
      (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema checked parameters prepared values entries Hi Hglobals.
  rewrite (vector_parameters_equal _ _ _ _ _ _ prepared) in Hi.
  destruct (mapped_source_prepared _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared)
    (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)) _
    (vector_kernel_checked _ _ _ _ _ _ prepared) (vector_initialization _ _ _ _ _ _ prepared) _ _ Hi Hglobals)
    as [invocation [arguments [Ep [Ea Estate]]]].
  exists invocation,arguments;split;[|split;[exact Ea|exact Estate]].
  unfold source_launch_input,source_plan_contexts;rewrite (vector_plan_complete _ _ _ _ _ _ prepared);exact Ep.
Qed.

Theorem prepared_vector_collective_invariant : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (vector_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (vector_prepared_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  forall state,reachable_collective (prepared_initial invocation) state -> mapped_collective_admitted (listed_memory entries) state.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep state Hreachable.
  destruct (prepared_vector_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [initial [arguments [Einitial [Earguments Estate]]]].
  rewrite Ep in Einitial;inversion Einitial;subst initial.
  apply (mapped_collective_reachable (listed_memory entries) (prepared_initial invocation) state);[|exact Hreachable].
  rewrite Estate;apply (mapped_initial_launch_admitted
    (baseline_settings target (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))
    (baseline_barriers (selected_contract target))
    (materialize_participants (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)) CompleteLaunchParticipants)
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared))))
    (argument_environment arguments) (listed_memory entries) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared)))
    (vector_next_execution _ _ _ _ _ _ prepared)).
  - exact (initialization_contexts_checked _ _ _ _ (vector_initialization _ _ _ _ _ _ prepared)).
  - destruct (launch_kernel_check_sound _ _ _ (vector_kernel_checked _ _ _ _ _ _ prepared))
      as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hfixed _]]]]]]]]]];exact Hfixed.
  - destruct (launch_kernel_check_sound _ _ _ (vector_kernel_checked _ _ _ _ _ _ prepared)) as [_ [_ [_ [Hidentity Hrest]]]].
    eapply contract_argument_environment_injective;[|exact Hidentity|exact Earguments].
    rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros context Hcontext;eapply (generated_argument_environment _ _ _
      (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared)))
      schema values entries arguments _).
    + rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
    + exact Earguments.
    + exact (mapped_facts_generated _ _ _ _ _ _ (vector_next_execution _ _ _ _ _ _ prepared)).
Qed.
