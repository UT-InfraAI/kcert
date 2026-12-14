(** Contract-derived native facts apply to every checked execution stage.
    Refinement strength does not affect the preserved caller signature.
    Native interpretation retains the external backend correspondence premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Emit Require Import NormalizedPrinter ContractPrinter ContractBoundsPrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext OwnedStageRepresentation NumericalExecutionPass NumericalExecutionRecipe NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade.
From Kcert.Emit Require Import TargetMacroPrinter.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.
Section Metadata.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_native_parameters(handle:tracked_execution_handle context):=
 execution_stage_parameters _ _ _ _(tracked_execution_checked context handle).
Theorem tracked_native_parameters_preserved:forall handle,
 source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session))=tracked_native_parameters handle.
Proof.
 intros;exact(numerical_execution_candidate_parameters _ _ _ _ _ _ _ _
 (execution_handle_core context(tracked_execution_core context handle))).
Qed.
Definition tracked_native_noalias_mask(handle:tracked_execution_handle context):=
 native_noalias_mask(map snd(tracked_native_parameters handle))(session_schema _ session).
Definition tracked_native_index_bounds(handle:tracked_execution_handle context):=
 native_index_bound_mask(source_contract_index target)(map snd(tracked_native_parameters handle))(session_schema _ session).
Definition tracked_native_bound_plan(handle:tracked_execution_handle context):=
 contract_native_bound_plan(source_contract_index target)(tracked_native_parameters handle)(session_schema _ session)(tracked_execution_source context handle).
Definition tracked_emit_native(handle:tracked_execution_handle context):=
 print_contract_module_checked_with_macros
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end)
 (baseline_vector_transport(selected_contract target))(baseline_floating(selected_contract target))(map snd(tracked_native_parameters handle))(session_schema _ session)(tracked_execution_source context handle).
Definition tracked_emit_native_bounds(handle:tracked_execution_handle context)include_noalias:=
 print_contract_bounds_module_checked_with_native_origin(Some(source_api_native_origin target session))
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end)
 (baseline_vector_transport(selected_contract target))(baseline_floating(selected_contract target))(source_contract_index target)include_noalias
 (tracked_native_parameters handle)(session_schema _ session)(tracked_execution_source context handle).
Theorem tracked_native_noalias_immutable_callers:forall handle values entries position,
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session))))(session_schema _ session)values entries->
 nth_error(tracked_native_noalias_mask handle)position=Some true->native_noalias_argument values position.
Proof.
 intros handle values entries position Contract Marked;eapply native_noalias_mask_sound;[|exact Marked].
 rewrite <-(tracked_native_parameters_preserved handle);exact Contract.
Qed.
Theorem tracked_native_bound_predicates_immutable_callers:forall handle sites values entries,
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session))))(session_schema _ session)values entries->
 tracked_native_bound_plan handle=Some sites->forall position identity upper,In(position,identity,upper)sites->
 nth_error(tracked_native_parameters handle)position=Some(identity,ScalarType Index) /\
 exists bits,nth_error values position=Some(ScalarBinding(Bits Index bits)) /\ (bits<?upper)=true.
Proof.
 intros handle sites values entries Contract Plan position identity upper Member.
 eapply contract_native_bound_plan_predicates_true;[|exact Plan|exact Member].
 rewrite <-(tracked_native_parameters_preserved handle);exact Contract.
Qed.
Theorem tracked_native_index_bounds_immutable_callers:forall handle values entries position upper,
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session))))(session_schema _ session)values entries->
 nth_error(tracked_native_index_bounds handle)position=Some(Some upper)->
 exists bits,nth_error values position=Some(ScalarBinding(Bits Index bits)) /\
 value_well_formed(source_contract_index target)(Bits Index bits) /\ 0<=bits<upper /\ 0<upper<scalar_half(source_contract_index target)Index.
Proof.
 intros handle values entries position upper Contract Bound;eapply native_index_bound_mask_sound;[|exact Bound].
 rewrite <-(tracked_native_parameters_preserved handle);exact Contract.
Qed.
End Metadata.
