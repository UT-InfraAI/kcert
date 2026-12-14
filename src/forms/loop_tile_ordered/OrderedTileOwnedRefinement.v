(** Exact complete caller-memory refinement for a checked ordered tile. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref KernelArguments StaticAttributions PhaseAdmission NormalizedInvocation Interleaving Barrier SourceInitialization.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import halfdot.HalfDotForm contextual.ContextualAdmission correspondence.OriginalInputOutputEvents admission.PrimitivePrefixAdmissionControl.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceAdmission NestedHalfDotSourceFocus.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax OriginalParallelCandidate ParallelPhaseCandidate ParallelPhaseOwnedStage.
From Kcert.Framework Require Import OwnedPureTransport OwnedControlInitialization OwnedCommonCut.
From Kcert.Domains.halfdot Require Import OriginalFiniteOwnedEventRoles.
From Kcert.Forms.loop_tile_ordered Require Import OwnedOrderedTilePublication.
From Kcert.Domains.halfdot Require Import OwnedLocalRefinement.
From Kcert.Forms.loop_tile_ordered Require Import Checked.
Import ListNotations.
Section Refinement.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable first:normalized_module.
Variable before_candidate:checked_parallel_phase_candidate target session bound initialized lanes first.
Variable second:normalized_module.
Variable after_candidate:checked_parallel_phase_candidate target session bound initialized lanes second.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let iw:=source_contract_index target.
Let before:=parallel_phase_owned_stage target session bound initialized lanes first before_candidate.
Let after:=parallel_phase_owned_stage target session bound initialized lanes second after_candidate.
Let old:=phase_candidate_preparation _ _ _ _ _ _ before_candidate.
Let new:=phase_candidate_preparation _ _ _ _ _ _ after_candidate.
Let old_kernel:=owned_preparation_kernel _ _ _ _ old.
Let new_kernel:=owned_preparation_kernel _ _ _ _ new.
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ before_candidate.
Let next_syntax:=phase_candidate_syntax _ _ _ _ _ _ after_candidate.
Let checked:=phase_candidate_protocol _ _ _ _ _ _ before_candidate.
Let operand_prefix:=half_dot_prefix(nested_dot_form _ _ _ _(initialized_nested_site _ _ _ initialized)).
Variable fresh width:nat.
Variable stride:Z.
Variable local_checked:checked_ordered_tile_local iw(launch_context_scope shape)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))fresh width stride
 (boolean_protocol_local syntax)(boolean_protocol_local next_syntax).
Hypothesis Interface:decoded_kernel_interface old_kernel=decoded_kernel_interface new_kernel.
Hypothesis Body:decoded_body(decoded_function_region new_kernel)=
 fold_right RegionDo(RegionDo(boolean_protocol_local next_syntax)(boolean_protocol_suffix syntax))(protocol_setup syntax).
Theorem ordered_tile_owned_refinement:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->owned_stage_outcome _ _ _ _ _ _ _ _ after input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 exact(local_owned_refinement target session bound initialized lanes first before_candidate second after_candidate
 (ordered_tile_local_replacement iw(launch_context_scope shape)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))fresh width stride
 (boolean_protocol_local syntax)(boolean_protocol_local next_syntax)local_checked)Interface Body).
Qed.
End Refinement.
