(** Finite compilation of a checked local tile into an exact owned-stage step. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import execution.StructuredEquality contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionHandle OwnedDecodedTransport OwnedPureTransport.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization OriginalParallelCandidate ParallelPhaseCandidate.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Forms.loop_tile_ordered Require Import OrderedTileOwnedStep.
From Kcert.Domains.halfdot Require Import OwnedLocalCheck.
From Kcert.Forms.loop_tile_ordered Require Import Checked.
From Kcert.Forms.loop_tile_ordered Require Import OrderedTileFactsCheck.
Definition ordered_tile_launch_shape_eq_dec(first second:launch_shape):{first=second}+{first<>second}.
Proof. repeat decide equality. Defined.
Definition certify_original_owned_ordered_tile_step target(session:source_session target)bound
 (initialized:compiled_halfdot_initialization target session bound)(lanes:Z)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))
 (next:normalized_module)(fresh width:nat)(stride:Z):option(@exact_execution_step target session source checked).
Proof.
 refine(certify_owned_local_step target session bound initialized lanes source checked next _).
 intros facts old candidate.
 destruct(certify_ordered_tile_local(source_contract_index target)(launch_context_scope(original_parallel_shape target session bound initialized lanes))
 facts fresh width stride(certify_contextual_launch_instruction(source_contract_index target)(original_parallel_shape target session bound initialized lanes))old candidate)as[local|];[|exact None].
 exact(Some(ordered_tile_local_replacement(source_contract_index target)(launch_context_scope(original_parallel_shape target session bound initialized lanes))
 facts fresh width stride old candidate local)).
Defined.
Definition certify_owned_ordered_tile_step target(session:source_session target)bound
 (initialized:compiled_halfdot_initialization target session bound)(lanes:Z)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))
 (next:normalized_module)(fresh width:nat)(stride:Z):option(@exact_execution_step target session source checked):=
 match certify_current_owned_ordered_tile_step target session source checked next fresh width stride with
 |Some step=>Some step
 |None=>certify_original_owned_ordered_tile_step target session bound initialized lanes source checked next fresh width stride end.
Theorem owned_ordered_tile_check_refuses_legacy:forall target session bound initialized lanes source previous next fresh width stride,
 certify_owned_ordered_tile_step target session bound initialized lanes source(ExistingExecutionStage previous)next fresh width stride=None.
Proof. reflexivity. Qed.
