(** Exact step assembly preserves the current owned preparation and policy anchor. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle OwnedDecodedTransport OwnedPureTransport.
From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate ParallelPhaseOwnedStage OriginalParallelCandidate NestedHalfDotContextInitialization OriginalParallelSyntax.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Forms.loop_tile_ordered Require Import OrderedTileOwnedRefinement.
From Kcert.Domains.halfdot Require Import OwnedLocalStep.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl.
From Kcert.Forms.loop_tile_ordered Require Import Checked.
Section Assembly.
Context target(session:source_session target)bound(initialized:compiled_halfdot_initialization target session bound)lanes source
 original original_selector(previous:checked_source_stage target original original_selector(session_schema _ session))
 (before:admitted_owned_source_stage target original original_selector(session_schema _ session)previous source(session_selector _ session)
 (original_parallel_shape target session bound initialized lanes)).
Variable old_candidate:checked_parallel_phase_candidate target session bound initialized lanes source.
Variable next:normalized_module.
Variable new_candidate:checked_parallel_phase_candidate target session bound initialized lanes next.
Let old:=phase_candidate_preparation _ _ _ _ _ _ old_candidate.
Let after:=phase_candidate_preparation _ _ _ _ _ _ new_candidate.
Let old_kernel:=owned_preparation_kernel _ _ _ _ old.
Let new_kernel:=owned_preparation_kernel _ _ _ _ after.
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ old_candidate.
Let next_syntax:=phase_candidate_syntax _ _ _ _ _ _ new_candidate.
Let checked:=phase_candidate_protocol _ _ _ _ _ _ old_candidate.
Variable fresh width:nat.
Variable stride:BinNums.Z.
Variable local_checked:checked_ordered_tile_local(source_contract_index target)
 (launch_context_scope(original_parallel_shape target session bound initialized lanes))
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))fresh width stride
 (boolean_protocol_local syntax)(boolean_protocol_local next_syntax).
Hypothesis Current:decoded_kernel_runtime(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ before))=decoded_kernel_runtime old_kernel.
Hypothesis Interface:decoded_kernel_interface old_kernel=decoded_kernel_interface new_kernel.
Hypothesis Body:Kcert.Spec.ir.NormalizedStructured.decoded_body(decoded_function_region new_kernel)=
 fold_right Kcert.Spec.ir.StructuredIR.RegionDo
 (Kcert.Spec.ir.StructuredIR.RegionDo(boolean_protocol_local next_syntax)(boolean_protocol_suffix syntax))(protocol_setup syntax).
Definition owned_ordered_tile_exact_step:
 @exact_execution_step target session source(OwnedExecutionStage original original_selector previous
 (original_parallel_shape target session bound initialized lanes)before).
Proof.
 exact(owned_local_exact_step target session bound initialized lanes source original original_selector previous before old_candidate next new_candidate
 (ordered_tile_local_replacement(source_contract_index target)(launch_context_scope(original_parallel_shape target session bound initialized lanes))
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))fresh width stride
 (boolean_protocol_local syntax)(boolean_protocol_local next_syntax)local_checked)Current Interface Body).
Defined.
End Assembly.
