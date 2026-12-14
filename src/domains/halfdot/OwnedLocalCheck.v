(** Finite phase checks compose a pass certificate with the current owned stage. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import execution.StructuredEquality contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionHandle OwnedDecodedTransport OwnedPureTransport.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization OriginalParallelCandidate ParallelPhaseCandidate.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import OwnedLocalStep.
From Kcert.Analyses Require Import rewrite.LocalReplacement.
Definition local_launch_shape_eq_dec(first second:launch_shape):{first=second}+{first<>second}.
Proof. repeat decide equality. Defined.
Definition certify_owned_local_step target(session:source_session target)bound
 (initialized:compiled_halfdot_initialization target session bound)(lanes:Z)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))
 (next:normalized_module)
 (local_checker:forall facts source candidate,option(checked_local_replacement(source_contract_index target)
 (launch_context_scope(original_parallel_shape target session bound initialized lanes))facts source candidate)):option(@exact_execution_step target session source checked).
Proof.
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(local_launch_shape_eq_dec shape(original_parallel_shape target session bound initialized lanes))as[Shape|DifferentShape];[subst shape|exact None].
 destruct(certify_parallel_phase_candidate target session bound initialized lanes source)as[old_candidate|];[|exact None].
 destruct(certify_parallel_phase_candidate target session bound initialized lanes next)as[new_candidate|];[|exact None].
 set(old:=phase_candidate_preparation _ _ _ _ _ _ old_candidate).
 set(after:=phase_candidate_preparation _ _ _ _ _ _ new_candidate).
 set(syntax:=phase_candidate_syntax _ _ _ _ _ _ old_candidate).
 set(next_syntax:=phase_candidate_syntax _ _ _ _ _ _ new_candidate).
 set(protocol:=phase_candidate_protocol _ _ _ _ _ _ old_candidate).
 destruct(decoded_kernel_runtime_eq_dec
 (owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned))
 (owned_preparation_kernel _ _ _ _ old))as[Current|DifferentCurrent];[|exact None].
 destruct(decoded_kernel_interface_eq_dec(owned_preparation_kernel _ _ _ _ old)(owned_preparation_kernel _ _ _ _ after))as[Interface|DifferentInterface];[|exact None].
 destruct(structured_region_eq_dec(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after)))
 (fold_right Kcert.Spec.ir.StructuredIR.RegionDo
 (Kcert.Spec.ir.StructuredIR.RegionDo(boolean_protocol_local next_syntax)(boolean_protocol_suffix syntax))(protocol_setup syntax)))as[Body|DifferentBody];[|exact None].
 destruct(local_checker
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ protocol)) (boolean_protocol_local syntax)(boolean_protocol_local next_syntax))as[local|];[|exact None].
 exact(Some(owned_local_exact_step target session bound initialized lanes source original original_selector previous owned old_candidate next new_candidate
 local Current Interface Body)).
Defined.
Theorem owned_local_check_refuses_legacy:forall target session bound initialized lanes source previous next local_checker,
 certify_owned_local_step target session bound initialized lanes source(ExistingExecutionStage previous)next local_checker=None.
Proof. reflexivity. Qed.
