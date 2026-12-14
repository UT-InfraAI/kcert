(** Actual source execution determines every partial word and validity word
    published by an ordinary independent worker before its barrier wait. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryTotality FiniteMemory Memref KernelArguments NormalizedInvocation Invocation LaunchContext StaticAttributions Interleaving Barrier Trace Progress ThreadStep ThreadCorrespondence.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Analyses.publication Require Import BlockWordPublication.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch OwnedSourcePreparation OwnedSourceStage.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryComponents IndependentCarrySourceResults IndependentCarryActualLane IndependentCarrySetupInitial IndependentCarryWorkerControls.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep BooleanLanePublication BooleanLanePublicationControl.
From Kcert.Analyses.vector Require Import LanePublicationControl.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualPublication.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let roles:=independent_front_roles _ _ _ _ _ _ _ front.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let tail_count:=List.length tail_ids.
Let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)).
Let shape:=readonly_output_shape(independent_front_coordinates _ _ _ _ _ _ _ front).

Theorem actual_independent_publication_words:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 invocation state limits physical instances origin setup
 lane worker_fuel partial_view flag_view,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 owned_source_prepare target source(session_selector _ session)shape(readonly_phase_preparation _ _ _ _ phase)input=Returned invocation->
 reachable_collective(prepared_initial invocation)state->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances(physical_access_context physical)=Returned origin->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory(prepared_initial invocation))(readonly_phase_initial_facts _ _ _ _ phase)origin->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory(prepared_initial invocation))(independent_front_facts _ _ _ _ _ _ _ front)setup->
 (lane<carry_site_lanes _ _ _ _ _ site)%nat->setup(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setup->
 ordinary_boolean_publication_evidence(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)
   syntax setup(collective_memory state)worker_fuel partial_view flag_view(Z.of_nat lane)->
 let after_tail:=independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation in
 let reduction_fuel:=independent_observation_reduction_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ observation in
 let source_values:=independent_observation_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation++
   skipn tail_count(independent_observation_full _ _ _ _ _ _ _ _ _ _ _ _ _ observation)in
 exists raw waiting final,
 lookup_bindings after_tail(independent_candidate_final_ids target session bound rows columns site)=Returned source_values/\
 eval_region_in_context reduction_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit[]
   (carry_column_reduction column)after_tail(source_entry_before column_entry)=Returned([],source_entry_after column_entry)/\
 nth_error source_values lane=Some(FloatingBinding(FloatBits Binary32 raw))/\
 actual_boolean_local_result_payload(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)
   syntax setup(collective_memory state)worker_fuel raw 1/\
 thread_execution(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)
   (ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))setup FinishThread)(collective_memory state)
   (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)waiting)final/\
 memory_initialized_extension(collective_memory state)final/\
 initialized_word(source_contract_memory target)final(view_allocation partial_view)(4*Z.of_nat lane)raw/\
 initialized_word(source_contract_memory target)final(view_allocation flag_view)(4*Z.of_nat lane)1/\
 waiting(protocol_flag_word_result syntax)=Some(ScalarBinding(Bits(Integer W32)1)).
Proof.
 intros input focus row column_entry observation invocation state limits physical instances origin setup lane worker_fuel partial_view flag_view
   Caller Row Column Prepared Reach RowCoordinate ColumnCoordinate Scope Context Origin OriginModels SetupModels Lane Tid Setup Publication after_tail reduction_fuel source_values.
 destruct observation as[local prefix_fuel parent loop_fuel after_full full_values tail_values observed_reduction_fuel observed_after_tail
   Bound Prefix Models Full FullTypes Bind AfterFull TailPrefix Positive TailLookup TailTypes Tail AfterTail FinalLookup Reduction Loop].
 cbn[independent_observation_after_tail]in after_tail;cbn[independent_observation_reduction_fuel]in reduction_fuel;
 cbn[independent_observation_tail independent_observation_full]in source_values.
 subst after_tail reduction_fuel source_values.
 destruct Publication as(lower&upper&stride&initial&raw&flag&worker_local&waiting&final&Lower&Upper&Stride&Initial&LowerRange&UpperRange&StrideRange&
   Local&Worker&WorkerBind&Raw&Flag&Published&Initialized&PartialWord&FlagWord&Waiting&Boolean).
 assert(Payload:actual_boolean_local_result_payload(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)
   syntax setup(collective_memory state)worker_fuel raw flag).
 { exists lower,upper,stride,initial;split;[exact Lower|];split;[exact Upper|];split;[exact Stride|];split;[exact Initial|];
   split;[exact LowerRange|];split;[exact UpperRange|];split;[exact StrideRange|exact Worker]. }
 destruct(actual_independent_setup_initial_values target session bound rows columns site source candidate names
   (PhysicalContext limits physical)(collective_memory(prepared_initial invocation))origin setup Context SetupModels Setup)
   as[InitialValues[UpperValue StrideValue]].
 change(lookup_bindings setup[protocol_partial_initial syntax;protocol_validity_initial syntax]=
   Returned[source_half_dot_zero;ScalarBinding(Bits(Integer W1)1)])in InitialValues.
 change(setup(protocol_upper_id syntax)=Some(ScalarBinding(Bits Index(carry_decoded_groups _ decoded(carry_site_full_tiles _ _ _ _ _ site)))))in UpperValue.
 change(setup(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat(carry_site_lanes _ _ _ _ _ site)))))in StrideValue.
 rewrite Tid in Lower;injection Lower as Lower;subst lower.
 rewrite UpperValue in Upper;injection Upper as Upper;subst upper.
 rewrite StrideValue in Stride;injection Stride as Stride;subst stride.
 rewrite InitialValues in Initial;injection Initial as Initial;subst initial.
 destruct(actual_complete_independent_worker_controls target session bound rows columns site source candidate
   (PhysicalContext limits physical)origin setup Setup)as[Induction[Carry[Bookkeeping Controls]]].
 change(protocol_induction_id syntax=independent_worker_induction roles)in Induction.
 change(protocol_partial_argument syntax=independent_worker_carry roles)in Carry.
 change(protocol_validity_argument syntax=independent_worker_bookkeeping roles)in Bookkeeping.
 rewrite Induction,Carry,Bookkeeping in Worker.
 destruct(actual_independent_lane_return target session bound rows columns site source candidate names input focus row column_entry local prefix_fuel parent
   loop_fuel after_full full_values tail_values invocation state limits physical instances origin setup lane worker_fuel raw flag
   Caller Row Column Bound Prefix Full FullTypes TailTypes Bind Loop Tail Prepared Reach RowCoordinate ColumnCoordinate Scope Context Origin OriginModels Lane Tid Setup Worker)
   as[At Valid];subst flag.
 exists raw,waiting,final.
 split;[exact FinalLookup|];split;[exact Reduction|];split;[exact At|];split;[exact Payload|];split;[exact Published|];split;[exact Initialized|];
 split;[exact PartialWord|];split;[exact FlagWord|exact Waiting].
Qed.
End ActualPublication.

End OutputProfile.
