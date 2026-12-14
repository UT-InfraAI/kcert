(** Actual source input allocations agree with every reachable owned worker
    memory. Both frames follow from the original caller and finite phase checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.readonly Require Import ReadonlyInputAllocationTransport.
From Kcert.Analyses.correspondence Require Import OriginalPrefixCallerProjection.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.execution Require Import InferredReadWriteFrames.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch OwnedSourcePreparation OwnedSourceStage.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryOutputParameter IndependentCarrySourceInputs.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase ReadonlyPreparedEvents.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_independent_source_owned_input_views:forall target session bound rows columns site source
 (candidate:checked_independent_carry_candidate target session bound rows columns site source)
 (names:checked_independent_runtime_names target session bound rows columns site source candidate)input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry environment invocation state,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 parameter_environment(decoded_function_parameters(carry_current_kernel target session))(input_values input)environment->
 owned_source_prepare target source(session_selector _ session)
   (readonly_output_shape(independent_front_coordinates _ _ _ _ _ _ _(independent_candidate_front _ _ _ _ _ _ _ candidate)))
   (readonly_phase_preparation _ _ _ _(independent_front_phase _ _ _ _ _ _ _(independent_candidate_front _ _ _ _ _ _ _ candidate)))input=Returned invocation->
 reachable_collective(prepared_initial invocation)state->
 fixed_views_memory_agree(independent_candidate_input_views target session)environment
   (source_entry_before column_entry)(collective_memory state).
Proof.
 intros target session bound rows columns site source candidate names input focus row column_entry environment invocation state
 Caller Row Column Parameters Prepared Reach.
 pose(front:=independent_candidate_front _ _ _ _ _ _ _ candidate).
 pose(phase:=independent_front_phase _ _ _ _ _ _ _ front).
 destruct(readonly_output_prepared_events _ _ _ _ phase input invocation Caller Prepared)
   as[Phase[output[Output[Element[Space[Offset[Extents[Strides[Roles Frames]]]]]]]]].
 specialize(Frames state Reach).
 rewrite(readonly_phase_signature _ _ _ _ phase)in Frames.
 pose proof(independent_candidate_input_scope target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as Scope.
 rewrite Scope in Frames.
 eapply fixed_views_memory_agree_trans.
 - apply fixed_views_memory_agree_sym.
   eapply(actual_independent_source_input_views target session bound rows columns site source candidate names input focus row column_entry environment);
     [exact Caller|exact Row|exact Column|exact Parameters].
 - intros id binding view Inside Known Layout.
   unfold independent_candidate_input_views in Inside;apply nodup_In in Inside.
   apply Frames.
   pose proof(separated_direct_loads_are_direct _ _ _ _
     (independent_source_inputs_separated target session bound rows columns site source candidate))as Direct.
   eapply direct_parameter_view_original_input_member;[exact Parameters|exact Direct|exact Inside|exact Known|exact Layout].
Qed.

End OutputProfile.
