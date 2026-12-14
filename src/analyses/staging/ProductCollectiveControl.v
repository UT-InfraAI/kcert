(** Lift the checked actual product controller through real collective
    interleavings. Residual admission supplies completion and original headers. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier FixedViews
 AccessEvents Trace MemoryTotality SingleThread Ordering Progress OperationalCommutation BlockCommutation PhaseAdmission LaunchCoverage CompactParticipants.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Analyses Require Import execution.IterationControl execution.StructuredControlFrame
 collective.CollectiveControlInvariant collective.IterationCollective base.LaunchInitialization base.ContractInitialization
 contextual.ContextualValueCollectiveAdmission admission.MappedCollectiveAdmission admission.IndependentCollectiveAdmission
 staging.RegisterProductRegion staging.DenseOutputSource.
From Kcert.Analyses.staging Require Import ProductPhaseAdmission ProductAccessAdmission ProductPublicationControl ProductEventIndependence.
Import ListNotations.
Section Collective.
Context(settings:interleaving_settings)(capabilities:barrier_capabilities)(contexts:list launch_context)
 (schema:input_contract_schema)(parameters:list(nat*runtime_type))(base:nat)(geometry:register_product_geometry)(description:dense_output_source).
Let iw:=launch_index_width(settings_limits settings).
Let cfg:=settings_memory settings.
Let shape:=settings_shape settings.
Let body:=register_product_source_region base geometry description.
Variable checked:checked_product_phase_source iw cfg shape schema parameters base geometry description.
Let publication:=access_publication _ _ _ _ _ _ _ _(phase_access_source _ _ _ _ _ _ _ _ checked).
Context(values:list runtime_binding)(entries:list allocation_entry)(arguments:list kernel_argument).
Hypothesis Caller:input_contract_valid iw cfg(map snd parameters)schema values entries.
Hypothesis Arguments:attach_arguments parameters values=Returned arguments.
Hypothesis Contexts:check_launch_contexts settings contexts=Returned tt.
Let initial:=argument_environment arguments.
Let launch:=initial_launch_state settings capabilities contexts body initial(listed_memory entries).
Definition product_collective_local(_settings:interleaving_settings)physical control:=exists rows,
 (forall current memory next final,
  checked_product_control iw cfg shape schema parameters base geometry description publication(settings_limits settings)physical values arguments rows current->
  step_thread iw cfg(PhysicalContext(settings_limits settings)physical)current memory=Returned(next,final)->
  checked_product_control iw cfg shape schema parameters base geometry description publication(settings_limits settings)physical values arguments rows next)/\
 checked_product_control iw cfg shape schema parameters base geometry description publication(settings_limits settings)physical values arguments rows control/\
 structured_control_frame body(parameter_environment parameters values)control.

Theorem checked_product_collective_initial:
 collective_control_invariant descriptor_injective product_collective_local launch.
Proof.
 unfold launch;eapply collective_control_invariant_initial.
 - eapply checked_contexts_bound;exact Contexts.
 - exact(phase_fixed_views _ _ _ _ _ _ _ _ checked).
 - eapply contract_argument_environment_injective;
   [exact Caller|exact(phase_identity_parameters _ _ _ _ _ _ _ _ checked)|exact Arguments].
 - intros physical Member.
   assert(Bound:check_bound_launch_context(settings_limits settings)shape physical=Returned tt).
   { apply(proj1(Forall_forall _ _)(checked_contexts_bound _ _ Contexts));exact Member. }
   destruct(every_caller_has_actual_product_controller iw cfg shape schema parameters base geometry description publication
    (settings_limits settings)physical values arguments eq_refl Bound(phase_parameter_ids _ _ _ _ _ _ _ _ checked)Arguments entries Caller)
    as[rows[First Closed]].
   exists rows;split;[exact Closed|];split;[exact First|].
   split;[constructor|];split;[|exact I].
   eapply attached_parameter_environment;[exact(phase_parameter_ids _ _ _ _ _ _ _ _ checked)|exact Arguments].
Qed.
Theorem checked_product_collective_reachable : forall state,reachable_collective launch state->
 collective_control_invariant descriptor_injective product_collective_local state.
Proof.
 eapply collective_control_invariant_reachable;[|exact checked_product_collective_initial].
 intros physical control memory active final Bound Inv Step.
 destruct Inv as[rows[Closed[Control Frame]]].
 exists rows;split;[exact Closed|];split;[eapply Closed;eassumption|].
 eapply structured_control_step_frame.
 - intros before after Extend Parameters;eapply parameter_environment_preserved;eassumption.
 - eapply bound_context_execution;exact Bound.
 - exact Frame.
 - exact Step.
Qed.
Definition checked_product_collective_admitted:
 contextual_value_collective_admitted(contextual.ContextualAdmission.launch_context_scope shape)(listed_memory entries)launch.
Proof.
 unfold launch;eapply contextual_value_caller_launch_admitted;
 [exact(phase_candidate_admission _ _ _ _ _ _ _ _ checked)|exact Contexts|exact(phase_fixed_views _ _ _ _ _ _ _ _ checked)|exact Caller|exact Arguments|].
 eapply contract_argument_environment_injective;
 [exact Caller|exact(phase_identity_parameters _ _ _ _ _ _ _ _ checked)|exact Arguments].
Defined.

Theorem checked_product_collective_independent : collective_accesses_independent launch.
Proof.
 intros first_state second_state first_index second_index first_thread second_thread a b FirstReach SecondReach FirstAt SecondAt FirstAccess SecondAccess Owners.
 assert(FirstInv:participant_control_invariant descriptor_injective product_collective_local(collective_settings first_state)first_thread).
 { apply(proj1(Forall_forall _ _)(checked_product_collective_reachable _ FirstReach));eapply nth_error_In;exact FirstAt. }
 assert(SecondInv:participant_control_invariant descriptor_injective product_collective_local(collective_settings second_state)second_thread).
 { apply(proj1(Forall_forall _ _)(checked_product_collective_reachable _ SecondReach));eapply nth_error_In;exact SecondAt. }
 pose proof(reachable_collective_settings _ _ FirstReach)as FirstSettings.
 pose proof(reachable_collective_settings _ _ SecondReach)as SecondSettings.
 change(collective_settings first_state=settings)in FirstSettings.
 change(collective_settings second_state=settings)in SecondSettings.
 rewrite FirstSettings in FirstInv,FirstAccess;rewrite SecondSettings in SecondInv,SecondAccess.
 destruct FirstInv as[first[first_control[FirstThread[FirstBound[FirstViews[first_rows[FirstClosed[FirstControl FirstFrame]]]]]]]].
 destruct SecondInv as[second[second_control[SecondThread[SecondBound[SecondViews[second_rows[SecondClosed[SecondControl SecondFrame]]]]]]]].
 rewrite FirstThread in FirstAccess;rewrite SecondThread in SecondAccess.
 cbn[collective_access single_thread collective_thread thread_context thread_state]in FirstAccess,SecondAccess.
 eapply checked_product_distinct_actual_accesses_independent;
 [reflexivity|exact FirstBound|exact SecondBound|exact Arguments|exact Caller|exact FirstControl|exact SecondControl|exact FirstFrame|exact SecondFrame| | |exact FirstAccess|exact SecondAccess|exact Owners].
 - apply initialized_extension_headers_equal.
   exact(proj1(contextual_value_collective_reachable _ _ _ _ checked_product_collective_admitted FirstReach)).
 - apply initialized_extension_headers_equal.
   exact(proj1(contextual_value_collective_reachable _ _ _ _ checked_product_collective_admitted SecondReach)).
Qed.
Definition checked_product_collective_phase
 (initialization:checked_launch_initialization settings capabilities body contexts):phase_source_certificate launch.
Proof.
 eapply independent_value_collective_phase;
 [exact checked_product_collective_admitted| |exact checked_product_collective_independent].
 exact(proj1(initialize_full_launch_sound _ _ _ _ _ _ (checked_full_launch_initialized _ _ _ _ initialization initial(listed_memory entries)))).
Defined.
End Collective.
